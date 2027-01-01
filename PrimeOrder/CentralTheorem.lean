module
public import PrimeOrder.Retraction

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime]
  {M : Lat ℤ_[p] (G × T)} {g b : G} {τ : T} (S : ClassChoice M g τ)
  [Fintype G] [Fintype T]

set_option maxHeartbeats 800000 in
theorem class_rank (hM : latProj (resLat M (MonoidHom.inl G T)))
    (hr : factors (LinearMap.id - (classB S).comp (classA S))) :
    ∀ e : (invariants M).ρ.asModule ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule,
      let L := (invariants S.N).ρ.asModule
      let A := e.toLinearMap.comp (classA S)
      (Module.Projective (MonoidAlgebra ℤ_[p] T) L ∨
        (Module.Projective (MonoidAlgebra ℤ_[p] T) A.ker ∧
          Nonempty (L ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule × A.ker))) ∧
      ((∀ x : T, p ∣ orderOf x → trace ℤ_[p] _ ((invariants S.N).ρ x) = 0) ∨
       (∀ x : T, p ∣ orderOf x → trace ℤ_[p] _ ((invariants S.N).ρ x) = 1)) ∧
      (∀ d : ℕ, Fintype.card T = p^d →
        Subsingleton L ∨ Nonempty (L ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule)) := by
  intro e L A
  let B := (classB S).comp e.symm.toLinearMap
  have he : B.comp A = (classB S).comp (classA S) := by
    apply LinearMap.ext
    intro x
    change classB S (e.symm (e (classA S x))) = classB S (classA S x)
    rw [e.symm_apply_apply]
  have h : factors (LinearMap.id - B.comp A) := by rw [he];exact hr
  have hc : latProj (resLat S.N (MonoidHom.inl (centralGroup g) T)) :=
    (proj_pieces (M := subgroupAction M (centralGroup g)) (X := S.N) (Y := S.P) (MonoidHom.inl (centralGroup g) T) S.e S.equiv
      (lat_restrict _ hM (centralGroup g))).1
  refine ⟨?_,trivial_retract_trace (invariants S.N).ρ A B h,
    fun d hd => fixed_rank_one S.N _ S.parts hc hd A B h⟩
  let D := MonoidAlgebra ℤ_[p] T
  let _ : Module D ℤ_[p] := inferInstanceAs (Module D (line ℤ_[p] T).ρ.asModule)
  have : IsScalarTower ℤ_[p] D ℤ_[p] := inferInstanceAs (IsScalarTower ℤ_[p] D (line ℤ_[p] T).ρ.asModule)
  exact rank_of_factors (R := ℤ_[p]) (S := D) (L := (invariants S.N).ρ.asModule) A B h

set_option maxHeartbeats 800000 in
theorem theorem2 (M : Lat ℤ_[p] (G × T)) (hM : latProj (resLat M (MonoidHom.inl G T)))
    (g : G) (hg : g^p = 1) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (hd : p ∣ Fintype.card T) :
    let τ := t ^ (Fintype.card T / p)
    Nonempty (ClassChoice M g τ) ∧
    ∀ S : ClassChoice M g τ,
    factors ((LinearMap.id : Module.End (MonoidAlgebra ℤ_[p] T) (invariants S.N).ρ.asModule) -
      (classB S).comp (classA S)) ∧
    (∀ b : G, b^p = 1 → ¬ IsConj g b → ∀ S' : ClassChoice M b τ,
      factors ((classB S').comp (classA S))) ∧
    (∀ x : T, p ∣ orderOf x →
      (∑ s : centralGroup g, if (centralPoint g,τ) ∈ Subgroup.zpowers (s,x)
        then trace ℤ_[p] M.V (M.ρ (s.val,x)) else 0) =
        (Fintype.card (centralGroup g) : ℤ_[p]) * trace ℤ_[p] _ ((invariants S.N).ρ x)) ∧
    (Fintype.card T = p →
      (∑ c : centralGroup g, if ¬p ∣ orderOf c then trace ℤ_[p] M.V (M.ρ (c.val*g,t)) else 0) =
        (Fintype.card (centralGroup g) : ℤ_[p]) * trace ℤ_[p] _ ((invariants S.N).ρ t)) ∧
    (∀ e : (invariants M).ρ.asModule ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule,
      let L := (invariants S.N).ρ.asModule
      let A := e.toLinearMap.comp (classA S)
      (Module.Projective (MonoidAlgebra ℤ_[p] T) L ∨
        (Module.Projective (MonoidAlgebra ℤ_[p] T) A.ker ∧
          Nonempty (L ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule × A.ker))) ∧
      ((∀ x : T, p ∣ orderOf x → trace ℤ_[p] _ ((invariants S.N).ρ x) = 0) ∨
       (∀ x : T, p ∣ orderOf x → trace ℤ_[p] _ ((invariants S.N).ρ x) = 1)) ∧
      (∀ d : ℕ, Fintype.card T = p^d →
        Subsingleton L ∨ Nonempty (L ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule))) := by
  intro τ
  have gen : Subgroup.zpowers t = ⊤ := top_unique (fun x _ => ht x)
  have ho : orderOf t = Fintype.card T := by
    rw [← Nat.card_zpowers,gen,Nat.card_eq_fintype_card,Fintype.card_congr
      (Subgroup.topEquiv (G := T)).toEquiv]
  have hτ : orderOf τ = p := by
    unfold τ
    rw [← ho]
    exact orderOf_pow_orderOf_div (orderOf_pos _).ne' (ho.symm ▸ hd)
  refine ⟨choose_class hM g hg t ht τ hτ,fun S => ?_⟩
  have hr := class_retraction S hM hg t ht hτ
  obtain ⟨ht₁,ht₂⟩ := class_trace S hM hg t ht hτ
  refine ⟨hr,fun b hb hn S' => class_orthogonal S hM hg t ht hτ hb hn S',
    ht₁,fun e => ht₂ ?_,class_rank S hM hr⟩
  unfold τ
  rw [e,Nat.div_self (Fact.out : Nat.Prime p).pos,pow_one]

end PrimeOrder
