module
public import PrimeOrder.Cyclic
public import PrimeOrder.Splitting

@[expose] public section
noncomputable section

open MonoidAlgebra LinearMap Finset
namespace PrimeOrder

variable {G R V : Type*} [Group G] [Fintype G] [CommRing R] [AddCommGroup V] [Module R V]

theorem projective_norm [Module (MonoidAlgebra R G) V] [IsScalarTower R (MonoidAlgebra R G) V]
    (hp : Module.Projective (MonoidAlgebra R G) V) :
    ∃ D : Module.End R V, ∀ x : V, ∑ g : G, of R G g • D (of R G g⁻¹ • x) = x := by
  classical
  let f : (V →₀ MonoidAlgebra R G) →ₗ[R] V := Finsupp.lsum R (fun x : V => ((basis G R).coord 1).smulRight x)
  have h (z : V →₀ MonoidAlgebra R G) : ∑ g : G, of R G g • f (of R G g⁻¹ • z) =
      Finsupp.linearCombination (MonoidAlgebra R G) (id : V → V) z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [smul_add,map_add,sum_add_distrib,ha,hb]
    | single x a =>
      have he (g : G) : (basis G R).coord 1 (of R G g⁻¹ • a) = a.coeff g := by
        change (single g⁻¹ (1 : R) * a).coeff 1 = _
        simp
      simp only [f,Finsupp.linearCombination_single,id_eq,Finsupp.smul_single,Finsupp.lsum_single,
        smulRight_apply,he,smul_comm (of R G _),← smul_assoc]
      rw [← sum_smul]
      exact congrArg (· • x) ((basis G R).sum_repr a)
  obtain ⟨s,hs⟩ := hp.out
  refine ⟨f.comp (s.restrictScalars R),fun x => ?_⟩
  simp only [comp_apply,restrictScalars_apply,map_smul,h]
  exact hs x

theorem coset_norm {A : Type*} [Ring A] (ρ : G →* Aˣ)
    (D : A) (h : ∑ g : G, conjugation (ρ g) D = 1) (K : Subgroup G) [Fintype K] :
    ∃ B : A, ∑ k : K, conjugation (ρ k.val) B = 1 := by
  classical
  let B := ∑ i : G ⧸ K, conjugation (ρ (Quotient.out i)⁻¹) D
  refine ⟨B,?_⟩
  unfold B
  simp only [map_sum]
  rw [sum_comm,← Fintype.sum_prod_type',← h]
  let f (a : (G ⧸ K) × K) := a.2.val * (Quotient.out a.1)⁻¹
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
    have rep (a : (G ⧸ K) × K) : ((↑((f a)⁻¹) : G ⧸ K)) = a.1 := by
      unfold f; rw [mul_inv_rev,inv_inv,QuotientGroup.mk_mul_of_mem _ (K.inv_mem a.2.property)]
      exact Quotient.out_eq' _
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    have hij : i = j := (rep (i,k)).symm.trans ((congrArg (fun y : G =>
      (↑(y⁻¹) : G ⧸ K)) he).trans (rep (j,l)))
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel he))
  apply Fintype.sum_equiv (Equiv.ofBijective _ hf)
  rintro ⟨i,k⟩
  change _ = conjugation (ρ (k.val * (Quotient.out i)⁻¹)) D
  rw [map_mul]
  simp [conjugation,mul_assoc]

variable {p : ℕ} [Fact p.Prime]

theorem vanishing_norm [Module ℤ_[p] V] (ρ : G →* (Module.End ℤ_[p] V)ˣ)
    (D : Module.End ℤ_[p] V) (h : ∑ g : G, conjugation (ρ g) D = 1)
    (x : G) (hx : p ∣ orderOf x) : trace ℤ_[p] V (ρ x).val = 0 := by
  classical
  let m := orderOf x / p
  let q := x ^ m
  have hm : m * p = orderOf x := Nat.div_mul_cancel hx
  have hm' : 0 < m := Nat.pos_of_ne_zero fun he => (orderOf_pos x).ne' (by rw [← hm,he,zero_mul])
  have hq : orderOf q = p := orderOf_pow_orderOf_div (orderOf_pos x).ne' hx
  obtain ⟨B,hB⟩ := coset_norm ρ D h (Subgroup.zpowers q)
  apply trace_from_transfer _ hm' (Fact.out : Nat.Prime p).pos _ B _ padic_separated
  · rw [hm,← map_pow,pow_orderOf_eq_one,map_one]
  · unfold transfer
    rw [← Fin.sum_univ_eq_sum_range,← hB]
    let t : Subgroup.zpowers q := ⟨q,Subgroup.mem_zpowers _⟩
    have ht : orderOf t = p := (Subgroup.orderOf_mk q _).trans hq
    have hb : Function.Bijective (fun i : Fin p => t ^ i.val) := by
      rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,Fintype.card_zpowers,hq]
      refine ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf ?_ ?_ h),rfl⟩
      · exact show i.val < orderOf t by rw [ht]; exact i.isLt
      · exact show j.val < orderOf t by rw [ht]; exact j.isLt
    apply Fintype.sum_equiv (Equiv.ofBijective _ hb)
    intro i
    change _ = conjugation (ρ (q ^ i.val)) B
    rw [← pow_mul,conjugation_pow_eq,← map_pow,pow_mul]

variable {T : Type*} [CommGroup T] [Fintype T] [Module ℤ_[p] V]
  [Module (MonoidAlgebra ℤ_[p] T) V] [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] T) V]

theorem projective_trace (hp : Module.Projective (MonoidAlgebra ℤ_[p] T) V)
    (x : T) (hx : p ∣ orderOf x) : trace ℤ_[p] V (act ℤ_[p] T V x).val = 0 := by
  obtain ⟨D,hD⟩ := projective_norm (R := ℤ_[p]) hp
  apply vanishing_norm (act ℤ_[p] T V) D _ x hx
  apply LinearMap.ext
  intro y
  rw [LinearMap.sum_apply]
  simp only [conjugation_apply,hD,Module.End.one_apply]

end PrimeOrder
