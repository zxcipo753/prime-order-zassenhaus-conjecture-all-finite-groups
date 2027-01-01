module
public import PrimeOrder.ProjectiveTrace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Int.GCD

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Finset
open scoped Classical
namespace PrimeOrder

variable {G V : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact p.Prime]
    [AddCommGroup V] [Module ℤ_[p] V]

def projectiveRestriction (ρ : Representation ℤ_[p] G V) (K : Subgroup G) : Prop :=
  Module.Projective (MonoidAlgebra ℤ_[p] K) (Representation.asModule (ρ.comp K.subtype))

theorem representation_norm (ρ : Representation ℤ_[p] G V) (K : Subgroup G)
    (h : projectiveRestriction ρ K) :
    ∃ D : Module.End ℤ_[p] V, ∑ k : K, conjugation (ρ.toHomUnits k.val) D = 1 := by
  let r : Representation ℤ_[p] K V := ρ.comp K.subtype
  let e := r.asModuleEquiv
  obtain ⟨D,hD⟩ := projective_norm (R := ℤ_[p]) (G := K) (V := r.asModule) h
  refine ⟨e.conj D,LinearMap.ext fun x => ?_⟩
  have es (k : K) (y : r.asModule) : e (of ℤ_[p] K k • y) = ρ k.val (e y) := by
    rw [show e = _ from rfl,Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of]; rfl
  have hd := congrArg e (hD (e.symm x))
  rw [map_sum,e.apply_symm_apply] at hd
  rw [LinearMap.sum_apply,Module.End.one_apply]
  refine Eq.trans ?_ hd
  apply sum_congr rfl
  intro k _
  rw [es,conjugation, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Module.End.mul_apply,Module.End.mul_apply,← map_inv,MonoidHom.coe_toHomUnits,
    MonoidHom.coe_toHomUnits,LinearEquiv.conj_apply,comp_apply,comp_apply]
  have hs : e.symm (ρ k.val⁻¹ x) = of ℤ_[p] K k⁻¹ • e.symm x := by
    apply e.injective
    rw [es,e.apply_symm_apply,e.apply_symm_apply]; rfl
  rw [LinearEquiv.coe_coe,LinearEquiv.coe_coe,hs]

theorem subgroup_trace_zero (ρ : Representation ℤ_[p] G V) (x : G)
    (hx : p ∣ orderOf x) (K : Subgroup G) (h : projectiveRestriction ρ K)
    (hm : x ^ (orderOf x / p) ∈ K) : trace ℤ_[p] V (ρ x) = 0 := by
  let m := orderOf x / p
  let q : K := ⟨x^m,hm⟩
  have he : orderOf q = p := (Subgroup.orderOf_mk _ _).trans
    (orderOf_pow_orderOf_div (orderOf_pos _).ne' hx)
  obtain ⟨D,hD⟩ := representation_norm ρ K h
  let σ := ρ.toHomUnits.comp K.subtype
  obtain ⟨B,hB⟩ := coset_norm σ D hD (Subgroup.zpowers q)
  have hm' : m*p = orderOf x := Nat.div_mul_cancel hx
  have hpos : 0 < m := Nat.pos_of_ne_zero fun e => (orderOf_pos x).ne' (by rw [← hm',e,zero_mul])
  apply trace_from_transfer (ρ.toHomUnits x) hpos hp.out.pos _ B _ padic_separated
  · rw [hm',← map_pow,pow_orderOf_eq_one,map_one]
  · unfold transfer
    rw [← Fin.sum_univ_eq_sum_range,← hB]
    let t : Subgroup.zpowers q := ⟨q,Subgroup.mem_zpowers _⟩
    have ht : orderOf t = p := (Subgroup.orderOf_mk q _).trans he
    have hb : Function.Bijective (fun i : Fin p => t ^ i.val) := by
      rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,Fintype.card_zpowers,he]
      refine ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf ?_ ?_ h),rfl⟩
      · exact show i.val < orderOf t by rw [ht]; exact i.isLt
      · exact show j.val < orderOf t by rw [ht]; exact j.isLt
    apply Fintype.sum_equiv (Equiv.ofBijective _ hb)
    intro i
    change _ = conjugation (ρ.toHomUnits ((x^m)^i.val)) B
    rw [← pow_mul,conjugation_pow_eq,← map_pow,pow_mul]

theorem contained_prime (x q : G) (hq : orderOf q = p) (h : q ∈ Subgroup.zpowers x) :
    x ^ (orderOf x / p) ∈ Subgroup.zpowers q := by
  have hd : p ∣ orderOf x := hq ▸ orderOf_dvd_of_mem_zpowers h
  have eq : Subgroup.zpowers q = Subgroup.zpowers (x ^ (orderOf x / p)) := by
    apply Subgroup.eq_of_le_of_card_ge
    · apply Subgroup.zpowers_le.mpr
      obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr h
      change x ^ i = q at hi
      have hh : (orderOf x / p)*p ∣ i*p := by
        rw [Nat.div_mul_cancel hd,orderOf_dvd_iff_pow_eq_one,pow_mul,hi,← hq,pow_orderOf_eq_one]
      obtain ⟨j,hj⟩ := Nat.dvd_of_mul_dvd_mul_right hp.out.pos hh
      rw [← hi,hj,pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · rw [Nat.card_zpowers,Nat.card_zpowers,hq,orderOf_pow_orderOf_div (orderOf_pos x).ne' hd]
  rw [eq]; exact Subgroup.mem_zpowers _

variable {C T N P : Type*} [Group C] [Fintype C] [Group T] [Fintype T]
    [AddCommGroup N] [Module ℤ_[p] N] [Module.Free ℤ_[p] N] [Module.Finite ℤ_[p] N]
    [AddCommGroup P] [Module ℤ_[p] P] [Module.Free ℤ_[p] P] [Module.Finite ℤ_[p] P]

omit [Fintype C] [Fintype T] [Module.Free ℤ_[p] N] [Module.Finite ℤ_[p] N] in
theorem commute_factors (ν : Representation ℤ_[p] (C × T) N) (x : T) (s : C) :
    Commute (ν (1,x)) ((ν.comp (MonoidHom.inl C T)) s) := by
  change ν (1,x) * ν (s,1) = ν (s,1) * ν (1,x)
  rw [← map_mul,← map_mul]; simp

theorem selected_trace (μ : Representation ℤ_[p] (C × T) V)
    (ν : Representation ℤ_[p] (C × T) N) (π : Representation ℤ_[p] (C × T) P)
    (e : V ≃ₗ[ℤ_[p]] N × P) (he : ∀ z y, e (μ z y) = (ν z (e y).1,π z (e y).2))
    (q : C × T) (hq : orderOf q = p) (hpq : projectiveRestriction π (Subgroup.zpowers q))
    (hn : ∀ z, q ∉ Subgroup.zpowers z → projectiveRestriction ν (Subgroup.zpowers z))
    (x : T) (hx : p ∣ orderOf x) :
    (∑ s : C, if q ∈ Subgroup.zpowers (s,x) then trace ℤ_[p] V (μ (s,x)) else 0) =
    (Fintype.card C : ℤ_[p]) * trace ℤ_[p] _
      (fixedAction (ν.comp (MonoidHom.inl C T)) (ν (1,x)) (commute_factors ν x)) := by
  rw [← fixed_trace]
  apply sum_congr rfl
  intro s _
  have hd : p ∣ orderOf (s,x) := hx.trans (orderOf_map_dvd (MonoidHom.snd C T) (s,x))
  rw [MonoidHom.comp_apply,← map_mul]
  have eq : MonoidHom.inl C T s * (1,x) = (s,x) := by simp
  rw [eq]
  split
  · next h =>
    have ec : e.conj (μ (s,x)) = (ν (s,x)).prodMap (π (s,x)) := by
      apply LinearMap.ext
      intro y
      change e (μ (s,x) (e.symm y)) = _
      rw [he,e.apply_symm_apply]; rfl
    rw [← trace_conj' _ e,ec,trace_prodMap',
      subgroup_trace_zero π _ hd _ hpq (contained_prime _ q hq h),add_zero]
  · next h =>
    exact (subgroup_trace_zero ν _ hd _ (hn _ h)
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)).symm

theorem diagonal_prime_criterion (g c : C) (t : T) (ht : orderOf t = p) (hg : g^p = 1)
    (hc : Commute c g) :
    (g,t) ∈ Subgroup.zpowers (c*g,t) ↔ ¬p ∣ orderOf c := by
  have aux (i : ℕ) (h : i ≡ 1 [MOD p]) : g^i = g := by
    simpa using (pow_eq_pow_iff_modEq (x := g)).mpr
      (h.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hg))
  rw [← mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨i,he⟩ hd
    change (c*g,t)^i = (g,t) at he
    rw [Prod.pow_mk,hc.mul_pow,Prod.mk.injEq] at he
    have hi : i ≡ 1 [MOD p] := by
      rw [← ht,← pow_eq_pow_iff_modEq (x := t),pow_one]; exact he.2
    have hci : c^i = 1 := mul_right_cancel (show c^i*g = 1*g by rw [aux i hi] at he; rw [one_mul]; exact he.1)
    exact hp.out.not_dvd_one ((hi.dvd_iff dvd_rfl).mp
      (hd.trans (orderOf_dvd_iff_pow_eq_one.mpr hci)))
  · intro hd
    obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.out.coprime_iff_not_dvd.mpr hd).symm hp.out.one_lt
    have hi : orderOf c * m ≡ 1 [MOD p] := hm.trans (Nat.mod_eq_of_lt hp.out.one_lt).symm
    refine ⟨orderOf c * m,?_⟩
    change (c*g,t)^(orderOf c * m) = (g,t)
    have ht' : t^(orderOf c * m) = t := by
      simpa using (pow_eq_pow_iff_modEq (x := t)).mpr (show orderOf c * m ≡ 1 [MOD orderOf t] by
        rw [ht]; exact hi)
    rw [Prod.pow_mk,hc.mul_pow,ht',aux _ hi,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]

theorem prime_selected_trace (μ : Representation ℤ_[p] (C × T) V)
    (ν : Representation ℤ_[p] (C × T) N) (π : Representation ℤ_[p] (C × T) P)
    (e : V ≃ₗ[ℤ_[p]] N × P) (he : ∀ z y, e (μ z y) = (ν z (e y).1,π z (e y).2))
    (g : C) (hg : g^p = 1) (hc : ∀ c, Commute c g) (t : T) (ht : orderOf t = p)
    (hpq : projectiveRestriction π (Subgroup.zpowers (g,t)))
    (hn : ∀ z, (g,t) ∉ Subgroup.zpowers z → projectiveRestriction ν (Subgroup.zpowers z)) :
    (∑ c : C, if ¬p ∣ orderOf c then trace ℤ_[p] V (μ (c*g,t)) else 0) =
    (Fintype.card C : ℤ_[p]) * trace ℤ_[p] _
      (fixedAction (ν.comp (MonoidHom.inl C T)) (ν (1,t)) (commute_factors ν t)) := by
  have ho : orderOf (g,t) = p := by
    rw [Prod.orderOf]; dsimp only
    rw [ht]; exact Nat.dvd_antisymm (Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one hg) dvd_rfl)
      (Nat.dvd_lcm_right _ _)
  rw [← selected_trace μ ν π e he _ ho hpq hn t (dvd_of_eq ht.symm)]
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro c
  simp only [show Equiv.mulRight g c = c*g from rfl,diagonal_prime_criterion _ _ _ ht hg (hc c)]

end PrimeOrder
