module
public import PrimeOrder.Classwise

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime]
  {M : Lat ℤ_[p] (G × T)} {g b : G} {τ : T} (S : ClassChoice M g τ)

theorem classIn_add (x y : S.N.V) : S.e.invFun (x + y, 0) = S.e.invFun (x, 0) + S.e.invFun (y, 0) := by
  apply S.e.injective
  change S.e (S.e.symm (x + y, 0)) = S.e (S.e.symm (x, 0) + S.e.symm (y, 0))
  rw [map_add, S.e.apply_symm_apply, S.e.apply_symm_apply, S.e.apply_symm_apply, Prod.mk_add_mk, add_zero]

theorem classIn_smul (c : ℤ_[p]) (x : S.N.V) : S.e.invFun (c • x, 0) = c • S.e.invFun (x, 0) := by
  apply S.e.injective
  change S.e (S.e.symm (c • x, 0)) = S.e (c • S.e.symm (x, 0))
  rw [map_smul, S.e.apply_symm_apply, S.e.apply_symm_apply, Prod.smul_mk, smul_zero]

abbrev classIn : S.N.V →ₗ[ℤ_[p]] M.V where
  toFun x := S.e.invFun (x, 0)
  map_add' := classIn_add S
  map_smul' := classIn_smul S

abbrev classOut : M.V →ₗ[ℤ_[p]] S.N.V where
  toFun x := (S.e x).1
  map_add' x y := congrArg Prod.fst (S.e.map_add x y)
  map_smul' c x := congrArg Prod.fst (S.e.map_smul c x)

theorem class_inclusion : intertwines S.N (subgroupAction M (centralGroup g)) (classIn S) := by
  intro a x
  apply S.e.injective
  let e := S.e
  change e (e.symm (S.N.ρ a x,0)) = e ((subgroupAction M (centralGroup g)).ρ a (e.symm (x,0)))
  have eq := S.equiv a (e.symm (x,0))
  rw [LinearEquiv.coe_coe,show S.e = e by rfl,e.apply_symm_apply] at eq
  rw [e.apply_symm_apply,eq]
  exact Prod.ext rfl (map_zero (S.P.ρ a)).symm

theorem class_projection : intertwines (subgroupAction M (centralGroup g)) S.N (classOut S) :=
  fun a x => congrArg Prod.fst (S.equiv a x)

abbrev classB := groupMap (project_fixed_eqv (class_projection S))

variable [Fintype G] [Fintype T]

abbrev classA := groupMap (transfer_fixed_eqv (class_inclusion S))

theorem class_kernel (hM : latProj (resLat M (MonoidHom.inl G T))) :
    latProj (resLat S.N (MonoidHom.snd (centralGroup g) T).ker.subtype) :=
  (proj_pieces _ S.e S.equiv (central_kernel M hM (centralGroup g))).1

theorem class_retraction (hM : latProj (resLat M (MonoidHom.inl G T))) (hg : g^p = 1)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (hτ : orderOf τ = p) :
    factors (LinearMap.id - (classB S).comp (classA S)) := by
  apply transfer_retraction (class_inclusion S) (class_projection S)
  · intro x
    change (S.e (S.e.symm (x,0))).1 = x
    rw [S.e.apply_symm_apply]
  · intro a ha
    exact positive_separation g g hg hg t ht τ hτ S.N S.N (class_kernel S hM)
      (class_kernel S hM) S.parts S.parts a
      (fun e => ha (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp e)))
      (transport_equivariant (class_inclusion S) (class_projection S) a)

theorem class_orthogonal (hM : latProj (resLat M (MonoidHom.inl G T))) (hg : g^p = 1)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (hτ : orderOf τ = p)
    (hb : b^p = 1) (hne : ¬ IsConj g b) (S' : ClassChoice M b τ) :
    factors ((classB S').comp (classA S)) := by
  apply transfer_orthogonality (class_inclusion S) (class_projection S')
  intro a
  exact positive_separation g b hg hb t ht τ hτ S'.N S.N (class_kernel S' hM)
    (class_kernel S hM) S'.parts S.parts a (fun e => hne (isConj_iff.mpr ⟨a,e⟩))
    (transport_equivariant (class_inclusion S) (class_projection S') a)

theorem class_trace (hM : latProj (resLat M (MonoidHom.inl G T))) (hg : g^p = 1)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (hτ : orderOf τ = p) :
    (∀ x : T, p ∣ orderOf x →
      (∑ s : centralGroup g, if (centralPoint g,τ) ∈ Subgroup.zpowers (s,x)
        then trace ℤ_[p] M.V (M.ρ (s.val,x)) else 0) =
        (Fintype.card (centralGroup g) : ℤ_[p]) * trace ℤ_[p] _ ((invariants S.N).ρ x)) ∧
    (τ = t →
      (∑ c : centralGroup g, if ¬p ∣ orderOf c then trace ℤ_[p] M.V (M.ρ (c.val*g,t)) else 0) =
        (Fintype.card (centralGroup g) : ℤ_[p]) * trace ℤ_[p] _ ((invariants S.N).ρ t)) := by
  obtain ⟨hc,hq⟩ := positive_data g hg τ hτ
  have hn := component_restriction (MonoidHom.snd (centralGroup g) T) t ht S.N _
    hc hq S.parts (class_kernel S hM)
  have hu (z) (hz : (centralPoint g,τ) ∉ Subgroup.zpowers z) :=
    hn (Subgroup.zpowers z) (fun e => hz (e (Subgroup.mem_zpowers _)))
  rw [Nat.card_zpowers] at hq
  constructor
  · exact selected_trace (subgroupAction M (centralGroup g)).ρ S.N.ρ S.P.ρ S.e S.equiv
      _ hq S.rest hu
  · intro he
    subst τ
    have hg' : centralPoint g ^ p = 1 := Subtype.ext hg
    have he' (c : centralGroup g) : Commute c (centralPoint g) :=
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp c.property)
    exact prime_selected_trace (subgroupAction M (centralGroup g)).ρ S.N.ρ S.P.ρ S.e S.equiv
      _ hg' he' t hτ S.rest hu

end PrimeOrder
