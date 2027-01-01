module
public import PrimeOrder.FixedTransfer

@[expose] public section
noncomputable section
open LinearMap Finset MulAction
open scoped Classical
namespace PrimeOrder

variable {G Ω : Type} [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
    {T : Type} [CommGroup T] [Fintype T] {p : ℕ} [Fact p.Prime]
    {X : Lat ℤ_[p] T} {Y : Lat ℤ_[p] (G × T)}

theorem orbit_sum (q : Ω) {A : Type} [AddCommGroup A] (f : G → A) (u : Ω → A)
    (h : ∀ g : G, u (g • q) = ∑ k : stabilizer G q, f (g*k.val)) :
    ∑ i : orbit G q, u i.val = ∑ g, f g := by
  let K := stabilizer G q
  let e := orbitEquivQuotientStabilizer G q
  let b (z : G ⧸ K) := Quotient.out z
  have he (z : G ⧸ K) : (e.symm z).val = b z • q := by
    have h₀ : ((b z : G) : G ⧸ K) = z := Quotient.out_eq' _
    exact (congrArg (fun a => (e.symm a).val) h₀.symm).trans
      (orbitEquivQuotientStabilizer_symm_apply G q (b z))
  let L (z : (G ⧸ K) × K) := b z.1 * z.2.val
  have hl : Function.Bijective L := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
    have hh (z) : ((L z : G) : G ⧸ K) = z.1 :=
      (QuotientGroup.mk_mul_of_mem _ z.2.property).trans (Quotient.out_eq' _)
    rintro ⟨a,c⟩ ⟨b,d⟩ eq
    have hab : a = b := (hh (a,c)).symm.trans
      ((congrArg (fun y : G => (y : G ⧸ K)) eq).trans (hh (b,d)))
    subst b
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  rw [← Equiv.sum_comp e.symm (fun i => u i.val),
    ← Equiv.sum_comp (Equiv.ofBijective L hl) f,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (congrArg u (he a)).trans (h _)

def stabilizerNorm (X : Lat ℤ_[p] T) (Y : Lat ℤ_[p] (G × T))
    (K : Subgroup G) (F : X.V →ₗ[ℤ_[p]] Y.V) : Prop :=
  ∃ L : X.V →ₗ[ℤ_[p]] Y.V, ∀ x,
    ∑ k : K, ∑ t : T, Y.ρ (k.val,t) (L (X.ρ t⁻¹ x)) = F x

theorem stab_zero (K : Subgroup G) : stabilizerNorm X Y K 0 :=
  ⟨0,by simp⟩

theorem orbit_factor (F : Ω → X.V →ₗ[ℤ_[p]] Y.V)
    (he : ∀ (g : G) q x, F (g • q) x = Y.ρ (g,1) (F q x))
    (h : ∀ q, stabilizerNorm X Y (stabilizer G q) (F q)) :
    ∃ L : X.V →ₗ[ℤ_[p]] (invariants Y).V, ∀ x,
      ∑ t : T, Y.ρ (1,t) (L (X.ρ t⁻¹ x)).val = ∑ q, F q x := by
  unfold stabilizerNorm at h
  choose L hL using h
  let I := orbitRel.Quotient G Ω
  let _ := Fintype.ofFinite I
  let w (i : I) := Quotient.out i
  let A := ∑ i : I, ∑ g : G, (Y.ρ (g,1)).comp (L (w i))
  have ha (x) : A x ∈ fixedSpace (Y.ρ.comp (MonoidHom.inl G T)) := by
    intro a
    change Y.ρ (a,1) _ = _
    simp only [A,LinearMap.sum_apply,comp_apply,map_sum]
    apply sum_congr rfl
    intro i _
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro g
    rw [← Module.End.mul_apply,← map_mul]
    simp
  refine ⟨A.codRestrict _ ha,fun x => ?_⟩
  let e := selfEquivSigmaOrbits G Ω
  have hh : (∑ q, F q x) = ∑ i : I, ∑ q : orbit G (w i), F q.val x := by
    rw [← Equiv.sum_comp e.symm (fun q => F q x),Fintype.sum_sigma]
    rfl
  rw [hh]
  change (∑ t : T, Y.ρ (1,t) (A (X.ρ t⁻¹ x))) = _
  simp only [A,LinearMap.sum_apply,comp_apply,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  symm
  apply orbit_sum (w i) _ (fun q => F q x)
  intro g
  rw [he,← hL (w i)]
  simp only [map_sum,← Module.End.mul_apply,← map_mul,Prod.mk_mul_mk,one_mul,mul_one]
  congr 2

end PrimeOrder
