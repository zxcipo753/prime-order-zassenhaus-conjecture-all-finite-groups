module
public import PrimeOrder.Regular

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime]

/-- The common-intersection assertion for nonidentity double cosets at one
centralizer. Both actions on the intersection are specified by transport. -/
def selfIntersections (p : ℕ) [Fact p.Prime] (g : G) (τ : T) : Prop :=
  let C := centralGroup g
  let Q := Subgroup.zpowers (inversePoint g,τ)
  ∀ N : Lat ℤ_[p] (C × T), selectedComponents N Q →
    latProj (resLat N (MonoidHom.snd C T).ker.subtype) →
    ∀ a : G, a ∉ C → ∀ u, ∀ h : intertwines (transported N C a)
      (subgroupAction N (MulAction.stabilizer C (a : G ⧸ C))) u, factors (groupMap h)

omit [Fact p.Prime] in
theorem diagonal_data (g : G) (hg : g^p = 1) (τ : T) (ht : orderOf τ = p) :
    Subgroup.zpowers (inversePoint g,τ) ≤ Subgroup.center (centralGroup g × T) ∧
    Nat.card (Subgroup.zpowers (inversePoint g,τ)) = p := by
  constructor
  · rw [Subgroup.zpowers_le,Subgroup.mem_center_iff]
    rintro ⟨a,b⟩
    refine Prod.ext (Subtype.ext ?_) (mul_comm b τ)
    have e : Commute a.val g := Subgroup.mem_centralizer_singleton_iff.mp a.property
    exact e.inv_right.eq
  · rw [Nat.card_zpowers,Prod.orderOf]; dsimp only
    rw [ht]
    have h : inversePoint g ^ p = 1 := by
      apply Subtype.ext
      change (g⁻¹)^p = 1
      rw [inv_pow,hg,inv_one]
    exact Nat.dvd_antisymm (Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one h) dvd_rfl)
      (Nat.dvd_lcm_right _ _)

variable [Fintype G] [Fintype T]

theorem summand_of_intersections (g : G) (hg : g^p = 1)
    (f : T →* MonoidAlgebra ℤ G) (hf : ∀ x, aug (f x) = 1)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (τ : T) (hτ : orderOf τ = p)
    (h : selfIntersections p g τ) : Nonempty (ClassSummand p g f τ) := by
  let M := fullAction p f
  let C := centralGroup g
  let Q := Subgroup.zpowers (inversePoint g,τ)
  obtain ⟨hc,hq⟩ := diagonal_data g hg τ hτ
  have hk := central_kernel M (full_projective p f) C
  obtain ⟨N,P,e,he,hn,hp,ho⟩ :=
    select_summands (MonoidHom.snd C T) t ht Q hc hq (subgroupAction M C) hk
  have hN := (proj_pieces _ e he hk).1
  let i := e.symm.toLinearMap.comp (inl ℤ_[p] N.V P.V)
  let b := (fst ℤ_[p] N.V P.V).comp e.toLinearMap
  have hi : intertwines N (subgroupAction M C) i := by
    intro a x
    apply e.injective
    change e (e.symm (N.ρ a x,0)) = e ((subgroupAction M C).ρ a (e.symm (x,0)))
    have eq := he a (e.symm (x,0))
    rw [LinearEquiv.coe_coe,e.apply_symm_apply] at eq
    rw [e.apply_symm_apply,eq]
    exact Prod.ext rfl (map_zero (P.ρ a)).symm
  have hb : intertwines (subgroupAction M C) N b := fun a x => congrArg Prod.fst (he a x)
  have eb (x) : b (i x) = x := by
    change (e (e.symm (x,0))).1 = x
    rw [e.apply_symm_apply]
  have hr := transfer_retraction hi hb eb (fun a ha => h N hn hN a ha _ (transport_equivariant hi hb a))
  obtain ⟨l⟩ := full_fixed_line p f hf
  let A := groupMap (transfer_fixed_eqv hi)
  let B := groupMap (project_fixed_eqv hb)
  refine ⟨⟨N.V,P.V,N.ρ,P.ρ,e,he,hp,fun z hz => ho (Subgroup.zpowers z)
      (fun hle => hz (hle (Subgroup.mem_zpowers _))),l.toLinearMap.comp A,B.comp l.symm.toLinearMap,?_⟩⟩
  have eq : (B.comp l.symm.toLinearMap).comp (l.toLinearMap.comp A) = B.comp A := by
    apply LinearMap.ext
    intro x
    change B (l.symm (l (A x))) = B (A x)
    rw [l.symm_apply_apply]
  rw [eq]
  exact hr

attribute [local instance] cycleComm

theorem unit_summand (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1) (hd : p ∣ orderOf u) (g : G) (hg : g^p = 1)
    (h : selfIntersections p g (cyclePoint u ^ (orderOf u / p))) :
    Nonempty (ClassSummand p g (cycleMap u) (cyclePoint u ^ (orderOf u / p))) := by
  have : Finite (Subgroup.zpowers u) := (orderOf_pos_iff.mp hu).finite_zpowers
  let _ := Fintype.ofFinite (Subgroup.zpowers u)
  have ht : orderOf (cyclePoint u) = orderOf u := Subgroup.orderOf_mk _ _
  have hgen (x : Subgroup.zpowers u) : x ∈ Subgroup.zpowers (cyclePoint u) := by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,Subtype.ext hk⟩
  have hh (x : Subgroup.zpowers u) : aug (cycleMap u x) = 1 := by
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr (hgen x)
    change cyclePoint u ^ k = x at hk
    rw [← hk,map_pow,aug_pow,show cycleMap u (cyclePoint u) = u.val from rfl,ha,one_pow]
  apply summand_of_intersections g hg (cycleMap u) hh _ hgen _ _ h
  rw [← ht]
  exact orderOf_pow_orderOf_div (orderOf_pos _).ne' (ht.symm ▸ hd)

theorem prime_from_intersections (u : (MonoidAlgebra ℤ G)ˣ) (hu : orderOf u = p)
    (ha : aug u.val = 1)
    (h : ∀ w : (MonoidAlgebra ℤ G)ˣ, orderOf w = p → aug w.val = 1 →
      ∀ g : G, orderOf g = p → selfIntersections p g (cyclePoint w)) :
    ∃ a : G, orderOf a = p ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) := by
  apply prime_from_summands u hu ha
  intro w hw hw' g hg
  have hp := (Fact.out : Nat.Prime p).pos
  have h' := unit_summand w (hw.symm ▸ hp) hw' (dvd_of_eq hw.symm) g
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hg))
  rw [hw,Nat.div_self hp,pow_one] at h'
  exact h' (h w hw hw' g hg)

theorem powers_from_intersections (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1)
    (h : ∀ (k r : ℕ) [Fact r.Prime], r ∣ orderOf (u^k) →
      ∀ g : G, g^r = 1 → selfIntersections r g (cyclePoint (u^k) ^ (orderOf (u^k) / r))) :
    ∀ (k r : ℕ), r.Prime → r ∣ orderOf (u^k) →
      (∀ g : G, fibre g (orderOf (u^k) / r) (u^k).val =
        epsilon g ((u^k).val ^ (orderOf (u^k) / r))) ∧
      ∃ a : G, orderOf a = r ∧ selected ((u^k).val ^ (orderOf (u^k) / r)) a := by
  apply fibres_of_powers u hu ha
  intro k r _ hd g hg
  exact unit_summand _ (Nat.pos_of_dvd_of_pos (orderOf_pow_dvd k) hu)
    (by rw [Units.val_pow_eq_pow_val,aug_pow,ha,one_pow]) hd g hg (h k r hd g hg)

end PrimeOrder
