module
public import PrimeOrder.Projective

@[expose] public section

noncomputable section
open MonoidAlgebra
namespace PrimeOrder

variable {U : Type*} [CommGroup U] [Fintype U] {p : ℕ} [hp : Fact p.Prime]

theorem generator_power (v : U) (hv : orderOf v = Fintype.card U) (a : U) :
    ∃ i : ℕ, v^i = a := by
  have h : Subgroup.zpowers v = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [Nat.card_zpowers, hv, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  exact mem_powers_iff_mem_zpowers.mpr (by rw [h]; exact Subgroup.mem_top a)

theorem prime_subgroup_power (v : U) (hv : orderOf v = Fintype.card U)
    {b : ℕ} (hc : Fintype.card U = p^(b+1))
    (a : U) (ha : a ≠ 1) : ∃ i : ℕ, a ^ i = v ^ (p^b) := by
  have hd : orderOf a ∣ p^(b+1) := hc ▸ orderOf_dvd_card
  have hp' : p ∣ orderOf a := by
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    cases j with
    | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hj))).elim
    | succ j => rw [hj,pow_succ]; exact dvd_mul_left _ _
  let y := a ^ (orderOf a / p)
  have hy : orderOf y = p := orderOf_pow_orderOf_div (orderOf_pos a).ne' hp'
  have hq : orderOf (v ^ (p^b)) = p := by
    have h := orderOf_pow_orderOf_div (x := v) (orderOf_pos v).ne'
      (show p ∣ orderOf v by rw [hv,hc,pow_succ]; exact dvd_mul_left _ _)
    rwa [hv,hc,pow_succ,Nat.mul_div_cancel _ hp.out.pos] at h
  have he : Subgroup.zpowers y = Subgroup.zpowers (v^(p^b)) := by
    apply Subgroup.eq_of_le_of_card_ge
    · apply Subgroup.zpowers_le.mpr
      obtain ⟨i,hi⟩ := generator_power v hv y
      have hdiv : orderOf v ∣ i*p := orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [pow_mul, hi, ← hy, pow_orderOf_eq_one])
      rw [hv, hc, pow_succ] at hdiv
      obtain ⟨j,hj⟩ := Nat.dvd_of_mul_dvd_mul_right hp.out.pos hdiv
      rw [← hi, hj, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · rw [Nat.card_zpowers, Nat.card_zpowers, hy, hq]
  have hmem : v ^ (p^b) ∈ Subgroup.zpowers y := by rw [he]; exact Subgroup.mem_zpowers _
  obtain ⟨j,hj⟩ := mem_powers_iff_mem_zpowers.mpr hmem
  exact ⟨(orderOf a / p)*j, by rw [pow_mul]; exact hj⟩

theorem hits_prime_element (v : U) (hv : orderOf v = Fintype.card U)
    {b : ℕ} (hc : Fintype.card U = p^(b+1)) (z : U) (hz : z ≠ 1)
    (r : ℕ) (hr : Nat.Coprime p r) :
    ∃ m : ℕ, 0 < m ∧ r ∣ m ∧ z^m = v ^ (p^b) := by
  have h : z^r ≠ 1 := by
    intro hzr
    have hd : orderOf z ∣ p^(b+1) := hc ▸ orderOf_dvd_card
    exact hz <| orderOf_eq_one_iff.mp <| ((hr.pow_left (b+1)).coprime_dvd_left hd).eq_one_of_dvd
      (orderOf_dvd_iff_pow_eq_one.mpr hzr)
  obtain ⟨i,hi⟩ := prime_subgroup_power v hv hc (z^r) h
  rw [← pow_mul] at hi
  refine ⟨r*i,Nat.pos_of_ne_zero (fun he => ?_),dvd_mul_right _ _,hi⟩
  rw [he,pow_zero] at hi
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hi.symm
  rw [hv,hc] at hd
  exact (Nat.not_le_of_lt (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self b)))
    (Nat.le_of_dvd (pow_pos hp.out.pos b) hd)

def projectiveOn (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [Module (MonoidAlgebra R U) W] (H : Subgroup U) : Prop :=
  letI := Module.compHom W (mapDomainAlgHom R R H.subtype).toRingHom
  Module.Projective (MonoidAlgebra R H) W

variable {W : Type*} [AddCommGroup W] [Module ℤ_[p] W]
  [Module (MonoidAlgebra ℤ_[p] U) W] [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] U) W]
  [Module.Finite ℤ_[p] W]

theorem projective_free {b : ℕ} (hc : Fintype.card U = p^b)
    (h : Module.Projective (MonoidAlgebra ℤ_[p] U) W) :
    Module.Free (MonoidAlgebra ℤ_[p] U) W := by
  have := group_ring_local hc
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] (MonoidAlgebra ℤ_[p] U) W
  exact Module.free_of_flat_of_isLocalRing

theorem subgroup_norm (q : U) (hq : orderOf q = p)
    (h : projectiveOn ℤ_[p] W (Subgroup.zpowers q)) :
    ∃ D : Module.End ℤ_[p] W, transfer (conjugation (act ℤ_[p] U W q)) p D = 1 := by
  classical
  let H := Subgroup.zpowers q
  let t : H := ⟨q, Subgroup.mem_zpowers q⟩
  let f := mapDomainAlgHom ℤ_[p] ℤ_[p] H.subtype
  let _ := Module.compHom W f.toRingHom
  have : IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] H) W := by
    apply IsScalarTower.of_algebraMap_smul
    intro r x
    change f (algebraMap ℤ_[p] _ r) • x = r • x
    rw [f.commutes, IsScalarTower.algebraMap_smul]
  have ht : orderOf t = p := (Subgroup.orderOf_mk q _).trans hq
  have hc : Fintype.card H = p := Fintype.card_zpowers.trans hq
  have hf : Module.Free (MonoidAlgebra ℤ_[p] H) W :=
    projective_free (b := 1) (hc.trans (pow_one _).symm) h
  obtain ⟨D,hD⟩ := free_norm (R := ℤ_[p]) (W := W) (U := H)
  have eq : act ℤ_[p] H W t = act ℤ_[p] U W q := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    rw [act_apply, act_apply]
    change mapDomain H.subtype (single t (1 : ℤ_[p])) • x = single q (1 : ℤ_[p]) • x
    rw [mapDomain_single]
    rfl
  rw [← cyclic_sum t (ht.trans hc.symm), ht, eq] at hD
  exact ⟨D,hD⟩

theorem conjugation_pow_eq {A : Type*} [Ring A] (u : Aˣ) (m : ℕ) :
    conjugation u ^ m = conjugation (u^m) := by
  apply RingHom.ext
  intro x
  rw [conjugation_power]
  rfl

variable [Module.Free ℤ_[p] W]

theorem lemma3 (v : U) (hv : orderOf v = Fintype.card U)
    {b : ℕ} (hc : Fintype.card U = p^(b+1))
    (h : Module.Projective (MonoidAlgebra ℤ_[p] U) W ∨
      projectiveOn ℤ_[p] W (Subgroup.zpowers (v^(p^b)))) :
    Module.Free (MonoidAlgebra ℤ_[p] U) W ∧
    ∀ z : U, z ≠ 1 → ∀ B : (Module.End ℤ_[p] W)ˣ, Nat.Coprime p (orderOf B) →
      (∀ g : U, Commute (act ℤ_[p] U W g) B) →
      LinearMap.trace ℤ_[p] W (↑(act ℤ_[p] U W z * B) : Module.End ℤ_[p] W) = 0 := by
  let ρ := act ℤ_[p] U W
  have hq : orderOf (v ^ (p^b)) = p := by
    have h' := orderOf_pow_orderOf_div (x := v) (orderOf_pos v).ne'
      (show p ∣ orderOf v by rw [hv,hc,pow_succ]; exact dvd_mul_left _ _)
    rwa [hv,hc,pow_succ,Nat.mul_div_cancel _ hp.out.pos] at h'
  have hD : ∃ D : Module.End ℤ_[p] W, transfer (conjugation (ρ v) ^ (p^b)) p D = 1 := by
    rcases h with h|h
    · have := projective_free hc h
      obtain ⟨E,he⟩ := free_norm (R := ℤ_[p]) (W := W) (U := U)
      rw [← cyclic_sum v hv, hv, hc, pow_succ] at he
      exact ⟨transfer (conjugation (ρ v)) (p^b) E, (transfer_comp _ _ _ _).trans he⟩
    · rw [conjugation_pow_eq, ← map_pow]
      exact subgroup_norm _ hq h
  obtain ⟨D,hd⟩ := hD
  constructor
  · obtain ⟨E,Y,_,he⟩ := transfer_lift _ D hd
    apply projective_free hc
    apply norm_unit_projective E
    rw [← cyclic_sum v hv, hv, hc, pow_succ, he]
    exact unit_perturbation Y
  · intro z hz B hB hcomm
    obtain ⟨m,hm,hr,he⟩ := hits_prime_element v hv hc z hz (orderOf B) hB
    have hpow : (ρ z * B)^m = ρ (v^(p^b)) := by
      rw [(hcomm z).mul_pow, orderOf_dvd_iff_pow_eq_one.mp hr, mul_one, ← map_pow, he]
    have hu : (ρ z * B)^(m*p) = 1 := by
      rw [pow_mul, hpow, ← map_pow, orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hq), map_one]
    apply trace_from_transfer _ hm hp.out.pos hu D _ padic_separated
    rw [conjugation_pow_eq, hpow, map_pow, ← conjugation_pow_eq]
    exact hd

end PrimeOrder
