module
public import PrimeOrder.Conclusions

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime]

def centralPoint (g : G) : centralGroup g :=
  ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

omit [Fact p.Prime] in
theorem positive_data (g : G) (hg : g^p = 1) (τ : T) (ht : orderOf τ = p) :
    Subgroup.zpowers (centralPoint g,τ) ≤ Subgroup.center (centralGroup g × T) ∧
    Nat.card (Subgroup.zpowers (centralPoint g,τ)) = p := by
  constructor
  · rw [Subgroup.zpowers_le,Subgroup.mem_center_iff]
    rintro ⟨a,b⟩
    refine Prod.ext (Subtype.ext ?_) (mul_comm b τ)
    have e : Commute a.val g := Subgroup.mem_centralizer_singleton_iff.mp a.property
    exact e.eq
  · rw [Nat.card_zpowers,Prod.orderOf]; dsimp only
    rw [ht]
    have h : centralPoint g ^ p = 1 := by
      apply Subtype.ext
      exact hg
    exact Nat.dvd_antisymm (Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one h) dvd_rfl)
      (Nat.dvd_lcm_right _ _)

omit [Fact p.Prime] in
theorem positive_unique [Fintype G] [Fintype T] (g : G) (hg : g^p = 1) (τ : T) (hτ : orderOf τ = p)
    (x : centralGroup g) (hx : (x,τ) ∈ Subgroup.zpowers (centralPoint g,τ)) :
    x = centralPoint g := by
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr hx
  change (centralPoint g,τ)^n = (x,τ) at hn
  rw [Prod.pow_mk,Prod.mk.injEq] at hn
  have hm : n ≡ 1 [MOD orderOf τ] := pow_eq_pow_iff_modEq.mp (hn.2.trans (pow_one _).symm)
  have hd : orderOf (centralPoint g) ∣ orderOf τ := by
    rw [hτ,orderOf_dvd_iff_pow_eq_one]
    apply Subtype.ext
    change g^p = 1
    exact hg
  exact hn.1.symm.trans ((pow_eq_pow_iff_modEq.mpr (hm.of_dvd hd)).trans (pow_one _))

variable [Fintype G] [Fintype T]

theorem positive_separation
    (g b : G) (hg : g^p = 1) (hb : b^p = 1)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (τ : T) (hτ : orderOf τ = p)
    (X : Lat ℤ_[p] (centralGroup b × T)) (Y : Lat ℤ_[p] (centralGroup g × T))
    (hx : latProj (resLat X (MonoidHom.snd (centralGroup b) T).ker.subtype))
    (hy : latProj (resLat Y (MonoidHom.snd (centralGroup g) T).ker.subtype))
    (sx : selectedComponents X (Subgroup.zpowers (centralPoint b,τ)))
    (sy : selectedComponents Y (Subgroup.zpowers (centralPoint g,τ)))
    (a : G) (ha : a*g*a⁻¹ ≠ b)
    {u : Y.V →ₗ[ℤ_[p]] X.V}
    (hu : intertwines (transported Y (centralGroup b) a)
      (subgroupAction X (MulAction.stabilizer (centralGroup b) (a : G ⧸ centralGroup g))) u) :
    factors (groupMap hu) := by
  let C := centralGroup g
  let D := centralGroup b
  let K := MulAction.stabilizer D (a : G ⧸ C)
  let k := K.subtype.prodMap (MonoidHom.id T)
  let l := (transportSub C D a).prodMap (MonoidHom.id T)
  have hk : Function.Injective k := K.subtype_injective.prodMap Function.injective_id
  have hl : Function.Injective l := (transport_injective C D a).prodMap Function.injective_id
  obtain ⟨cq,hq⟩ := positive_data b hb τ hτ
  obtain ⟨cw,hw⟩ := positive_data g hg τ hτ
  refine selected_factor (induction_proved p) k l hk hl (MonoidHom.snd D T) (MonoidHom.snd C T)
    rfl t ht X Y _ _ hq hw cq cw ?_ hx hy sx sy hu
  intro hQ _ he
  obtain ⟨⟨d,z⟩,hd⟩ := hQ (Subgroup.mem_zpowers _)
  change (d.val,z) = (centralPoint b,τ) at hd
  obtain ⟨heq,hz⟩ := Prod.mk.inj hd
  subst z
  have hmem : (d,τ) ∈ (Subgroup.zpowers (centralPoint g,τ)).comap l := by
    rw [he,Subgroup.mem_comap]
    change (d.val,τ) ∈ _
    rw [heq]
    exact Subgroup.mem_zpowers _
  have eq := positive_unique g hg τ hτ (transportSub C D a d) hmem
  have e : a⁻¹*d.val.val*a = g := congrArg Subtype.val eq
  rw [heq] at e
  change a⁻¹*b*a = g at e
  apply ha
  calc
    a*g*a⁻¹ = a*(a⁻¹*b*a)*a⁻¹ := by rw [e]
    _ = b := by group


theorem component_restriction {H : Type} [Group H] [Fintype H]
    (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (N : Lat ℤ_[p] H) (Q : Subgroup H) (cq : Q ≤ Subgroup.center H) (hq : Nat.card Q = p)
    (sx : selectedComponents N Q) (hx : latProj (resLat N r.ker.subtype))
    (J : Subgroup H) (hj : ¬ Q ≤ J) : latProj (resLat N J.subtype) := by
  obtain ⟨I,_,A,i,hi,ia,na,u,hu,eu,du⟩ := sx
  let V := resLat N J.subtype
  have hi' (a) : intertwines (resLat (A a) J.subtype) V (i a) := fun g => hi a g.val
  have hu' (a) : intertwines V (resLat (A a) J.subtype) (u a) := fun g => hu a g.val
  let F a := (groupMap (hi' a)).comp (groupMap (hu' a))
  have fact (a) : factors (F a) := by
    have hA : latProj (resLat (A a) r.ker.subtype) :=
      proj_retract hx (i a) (u a) (fun g => hi a g.val) (fun g => hu a g.val) (eu a)
    have := lemma8_restriction r t ht (A a) hA (ia a) Q cq hq (na a) J hj
    exact factors_of_projective _ _
  have e : (1 : Module.End (MonoidAlgebra ℤ_[p] J) V.ρ.asModule) = ∑ a, F a := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact (du x).symm
  exact projective_of_factor_unit 1 (show factors (1 : Module.End (MonoidAlgebra ℤ_[p] J) V.ρ.asModule)
    by rw [e];exact sum_factors _ fact)

structure ClassChoice (M : Lat ℤ_[p] (G × T)) (g : G) (τ : T) where
  N : Lat ℤ_[p] (centralGroup g × T)
  P : Lat ℤ_[p] (centralGroup g × T)
  e : M.V ≃ₗ[ℤ_[p]] N.V × P.V
  equiv : intertwines (subgroupAction M (centralGroup g)) (pairLat N P) e.toLinearMap
  parts : selectedComponents N (Subgroup.zpowers (centralPoint g,τ))
  rest : latProj (resLat P (Subgroup.zpowers (centralPoint g,τ)).subtype)

variable {M : Lat ℤ_[p] (G × T)} {g : G} {τ : T}

theorem choose_class (hM : latProj (resLat M (MonoidHom.inl G T)))
    (g : G) (hg : g^p = 1) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (τ : T) (hτ : orderOf τ = p) : Nonempty (ClassChoice M g τ) := by
  obtain ⟨hc,hq⟩ := positive_data g hg τ hτ
  obtain ⟨N,P,e,he,hn,hp,_⟩ := select_summands _ t ht _ hc hq _ (central_kernel M hM (centralGroup g))
  exact ⟨⟨N,P,e,he,hn,hp⟩⟩

end PrimeOrder
