module
public import PrimeOrder.Common

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra MulAction
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime]

theorem transport_injective (C D : Subgroup G) (a : G) :
    Function.Injective (transportSub C D a) := by
  intro d e he
  have h : a⁻¹*d.val.val*a = a⁻¹*e.val.val*a := congrArg Subtype.val he
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h)))

omit [Fact p.Prime] in
theorem point_unique [Fintype G] [Fintype T] (g : G) (hg : g^p = 1) (τ : T) (hτ : orderOf τ = p)
    (x : centralGroup g) (hx : (x,τ) ∈ Subgroup.zpowers (inversePoint g,τ)) :
    x = inversePoint g := by
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr hx
  change (inversePoint g,τ)^n = (x,τ) at hn
  rw [Prod.pow_mk,Prod.mk.injEq] at hn
  have hm : n ≡ 1 [MOD orderOf τ] := pow_eq_pow_iff_modEq.mp (hn.2.trans (pow_one _).symm)
  have hd : orderOf (inversePoint g) ∣ orderOf τ := by
    rw [hτ,orderOf_dvd_iff_pow_eq_one]
    apply Subtype.ext
    change (g⁻¹)^p = 1
    rw [inv_pow,hg,inv_one]
  exact hn.1.symm.trans ((pow_eq_pow_iff_modEq.mpr (hm.of_dvd hd)).trans (pow_one _))

variable [Fintype G] [Fintype T]

theorem transported_separation (law : inductionLaw p)
    (g b : G) (hg : g^p = 1) (hb : b^p = 1)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (τ : T) (hτ : orderOf τ = p)
    (X : Lat ℤ_[p] (centralGroup b × T)) (Y : Lat ℤ_[p] (centralGroup g × T))
    (hx : latProj (resLat X (MonoidHom.snd (centralGroup b) T).ker.subtype))
    (hy : latProj (resLat Y (MonoidHom.snd (centralGroup g) T).ker.subtype))
    (sx : selectedComponents X (Subgroup.zpowers (inversePoint b,τ)))
    (sy : selectedComponents Y (Subgroup.zpowers (inversePoint g,τ)))
    (a : G) (ha : a*g*a⁻¹ ≠ b)
    {u : Y.V →ₗ[ℤ_[p]] X.V}
    (hu : intertwines (transported Y (centralGroup b) a)
      (subgroupAction X (stabilizer (centralGroup b) (a : G ⧸ centralGroup g))) u) :
    factors (groupMap hu) := by
  let C := centralGroup g
  let D := centralGroup b
  let K := stabilizer D (a : G ⧸ C)
  let k := K.subtype.prodMap (MonoidHom.id T)
  let l := (transportSub C D a).prodMap (MonoidHom.id T)
  have hk : Function.Injective k := K.subtype_injective.prodMap Function.injective_id
  have hl : Function.Injective l := (transport_injective C D a).prodMap Function.injective_id
  obtain ⟨cq,hq⟩ := diagonal_data b hb τ hτ
  obtain ⟨cw,hw⟩ := diagonal_data g hg τ hτ
  refine selected_factor law k l hk hl (MonoidHom.snd D T) (MonoidHom.snd C T)
    rfl t ht X Y _ _ hq hw cq cw ?_ hx hy sx sy hu
  intro hQ _ he
  obtain ⟨⟨d,z⟩,hd⟩ := hQ (Subgroup.mem_zpowers _)
  change (d.val,z) = (inversePoint b,τ) at hd
  obtain ⟨heq,hz⟩ := Prod.mk.inj hd
  subst z
  have hmem : (d,τ) ∈ (Subgroup.zpowers (inversePoint g,τ)).comap l := by
    rw [he,Subgroup.mem_comap]
    change (d.val,τ) ∈ _
    rw [heq]
    exact Subgroup.mem_zpowers _
  have eq := point_unique g hg τ hτ (transportSub C D a d) hmem
  have e : a⁻¹*d.val.val*a = g⁻¹ := congrArg Subtype.val eq
  rw [heq] at e
  change a⁻¹*b⁻¹*a = g⁻¹ at e
  apply ha
  calc
    a*g*a⁻¹ = a*(a⁻¹*b⁻¹*a)⁻¹*a⁻¹ := by rw [e,inv_inv]
    _ = b := by group

theorem self_from_induction (law : inductionLaw p)
    (g : G) (hg : g^p = 1) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (τ : T) (hτ : orderOf τ = p) : selfIntersections p g τ := by
  intro N hs hx a ha u hu
  apply transported_separation law g g hg hg t ht τ hτ N N hx hx hs hs a _ hu
  exact fun h => ha (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h))

attribute [local instance] cycleComm

theorem unit_intersections (law : inductionLaw p) (u : (MonoidAlgebra ℤ G)ˣ)
    (hu : 0 < orderOf u) (hd : p ∣ orderOf u) (g : G) (hg : g^p = 1) :
    selfIntersections p g (cyclePoint u ^ (orderOf u / p)) := by
  have : Finite (Subgroup.zpowers u) := (orderOf_pos_iff.mp hu).finite_zpowers
  let _ := Fintype.ofFinite (Subgroup.zpowers u)
  have ht : orderOf (cyclePoint u) = orderOf u := Subgroup.orderOf_mk _ _
  have hgen (x : Subgroup.zpowers u) : x ∈ Subgroup.zpowers (cyclePoint u) := by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,Subtype.ext hk⟩
  apply self_from_induction law g hg _ hgen
  rw [← ht]
  exact orderOf_pow_orderOf_div (orderOf_pos _).ne' (ht.symm ▸ hd)

theorem prime_from_induction (law : inductionLaw p) (u : (MonoidAlgebra ℤ G)ˣ)
    (hu : orderOf u = p) (ha : aug u.val = 1) :
    ∃ a : G, orderOf a = p ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) := by
  apply prime_from_intersections u hu ha
  intro w hw _ g hg
  have hp := (Fact.out : Nat.Prime p).pos
  have h := unit_intersections law w (hw.symm ▸ hp) (dvd_of_eq hw.symm) g
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hg))
  rwa [hw,Nat.div_self hp,pow_one] at h

theorem powers_from_induction (law : ∀ r : ℕ, ∀ [Fact r.Prime], inductionLaw r)
    (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u) (ha : aug u.val = 1) :
    ∀ (k r : ℕ), r.Prime → r ∣ orderOf (u^k) →
      (∀ g : G, fibre g (orderOf (u^k) / r) (u^k).val =
        epsilon g ((u^k).val ^ (orderOf (u^k) / r))) ∧
      ∃ a : G, orderOf a = r ∧ selected ((u^k).val ^ (orderOf (u^k) / r)) a := by
  exact powers_from_intersections u hu ha fun k r _ hd g hg =>
    unit_intersections (law r) _ (Nat.pos_of_dvd_of_pos (orderOf_pow_dvd k) hu) hd g hg

end PrimeOrder
