module
public import PrimeOrder.Reduction

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {p : ℕ} [Fact p.Prime] {K H H' T : Type} [Group K] [Group H] [Group H'] [CommGroup T]
    [Fintype K] [Fintype H] [Fintype H'] [Fintype T]

omit [Fintype H] in
theorem embedding_projective (k : K →* H) (hk : Function.Injective k) (X : Lat ℤ_[p] H) :
    latProj (resLat X k) ↔ latProj (resLat X k.range.subtype) := by
  let e := MonoidHom.ofInjective hk
  rw [lat_norm,lat_norm]
  apply exists_congr
  intro D
  apply forall_congr'
  intro x
  have h : ∑ a : K, X.ρ (k a) (D (X.ρ (k a⁻¹) x)) =
      ∑ b : k.range, X.ρ b.val (D (X.ρ b.val⁻¹ x)) := by
    apply Fintype.sum_equiv e.toEquiv
    intro a
    rw [map_inv]
    rfl
  exact iff_of_eq (congrArg (· = x) h)

omit [Fintype T] in
theorem embedding_kernel (k : K →* H) (hk : Function.Injective k)
    (r : H →* T) (X : Lat ℤ_[p] H) (hx : latProj (resLat X r.ker.subtype)) :
    latProj (resLat (resLat X k) (r.comp k).ker.subtype) := by
  let d : (r.comp k).ker →* r.ker := (k.comp (r.comp k).ker.subtype).codRestrict _ fun a => a.property
  have hd : Function.Injective d := fun _ _ e => Subtype.ext (hk (congrArg Subtype.val e))
  exact (embedding_projective d hd _).mpr (lat_restrict _ hx _)

omit [Fintype H] in
theorem surviving (k : K →* H) (hk : Function.Injective k) (Q : Subgroup H)
    (hc : Q ≤ Subgroup.center H) (hq : Nat.card Q = p)
    (X : Lat ℤ_[p] H) (hn : ¬latProj (resLat X Q.subtype)) (h : Q ≤ k.range) :
    Q.comap k ≤ Subgroup.center K ∧ Nat.card (Q.comap k) = p ∧
    ¬latProj (resLat (resLat X k) (Q.comap k).subtype) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply hk
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (hc (show k a ∈ Q from ha)) _
  · rw [← Subgroup.card_map_of_injective (K := Q.comap k) hk,Subgroup.map_comap_eq_self h,hq]
  · intro hp
    let d := k.comp (Q.comap k).subtype
    have hd : Function.Injective d := hk.comp (Q.comap k).subtype_injective
    have e : d.range = Q := by
      ext y
      constructor
      · rintro ⟨a,rfl⟩
        exact a.property
      · intro hy
        obtain ⟨x,rfl⟩ := h hy
        exact ⟨⟨x,hy⟩,rfl⟩
    have hu := (embedding_projective d hd X).mp hp
    rw [e] at hu
    exact hn hu

/-- The restriction formulas proved by induction_proved, specialized to
kernel-projective indecomposables with the prescribed central subgroup. -/
def inductionLaw (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K H T : Type) [Group K] [Group H] [CommGroup T] [Fintype K] [Fintype H] [Fintype T]
    (k : K →* H), Function.Injective k → ∀ (r : H →* T) (t : T)
    (ht : ∀ x, x ∈ Subgroup.zpowers t) (X : Lat ℤ_[p] H) (Q : Subgroup H),
    Q ≤ Subgroup.center H → Nat.card Q = p → Q ≤ k.range → indecomposable X.ρ →
    latProj (resLat X r.ker.subtype) → ¬latProj (resLat X Q.subtype) →
    normFormulas k r t ht X (Q.comap k)

theorem common_factor (law : inductionLaw p)
    (k : K →* H) (l : K →* H') (hk : Function.Injective k) (hl : Function.Injective l)
    (r : H →* T) (s : H' →* T) (he : r.comp k = s.comp l)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (Y : Lat ℤ_[p] H') (Q : Subgroup H) (W : Subgroup H')
    (hq : Nat.card Q = p) (hw : Nat.card W = p)
    (cq : Q ≤ Subgroup.center H) (cw : W ≤ Subgroup.center H')
    (hne : Q ≤ k.range → W ≤ l.range → W.comap l ≠ Q.comap k)
    (hx : latProj (resLat X r.ker.subtype)) (hy : latProj (resLat Y s.ker.subtype))
    (ix : indecomposable X.ρ) (iy : indecomposable Y.ρ)
    (nx : ¬latProj (resLat X Q.subtype)) (ny : ¬latProj (resLat Y W.subtype))
    {f : Y.V →ₗ[ℤ_[p]] X.V} (hf : intertwines (resLat Y l) (resLat X k) f) :
    factors (groupMap hf) := by
  have h : (∃ (m : ℕ) (i : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (Fin m → MonoidAlgebra ℤ_[p] K))
      (j : (Fin m → MonoidAlgebra ℤ_[p] K) →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule),
      ∀ x, j (i x) = groupMap hf x) := by
    by_cases h₁ : Q ≤ k.range
    · by_cases h₂ : W ≤ l.range
      · obtain ⟨_,q',x'⟩ := surviving k hk Q cq hq X nx h₁
        obtain ⟨c',w',y'⟩ := surviving l hl W cw hw Y ny h₂
        exact disjoint_comparisons k l r s he t ht X Y _ _ q' w' c' (hne h₁ h₂)
          (embedding_kernel k hk r X hx) (embedding_kernel l hl s Y hy) ix iy x' y'
          (law K H T k hk r t ht X Q cq hq h₁ ix hx nx)
          (law K H' T l hl s t ht Y W cw hw h₂ iy hy ny) hf
      · exact absent_factor _ _ (Or.inr ((embedding_projective l hl Y).mpr
          (lemma8_restriction s t ht Y hy iy W cw hw ny _ h₂))) hf
    · exact absent_factor _ _ (Or.inl ((embedding_projective k hk X).mpr
        (lemma8_restriction r t ht X hx ix Q cq hq nx _ h₁))) hf
  obtain ⟨m,i,j,hij⟩ := h
  rw [show groupMap hf = j.comp i from (LinearMap.ext hij).symm]
  exact factors_of_projective i j

theorem sum_factors {S X Y : Type} [Ring S] [AddCommGroup X] [AddCommGroup Y]
    [Module S X] [Module S Y] {I : Type} [Fintype I]
    (f : I → X →ₗ[S] Y) (h : ∀ a, factors (f a)) : factors (∑ a, f a) := by
  choose u hu using h
  exact ⟨∑ a, u a,fun x => by simp only [LinearMap.sum_apply,map_sum,hu]⟩

theorem compose_factors {S X Y Z W : Type} [Ring S] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup W] [Module S X] [Module S Y] [Module S Z] [Module S W]
    {f : X →ₗ[S] Y} (h : factors f) (g : Y →ₗ[S] Z) (k : W →ₗ[S] X) :
    factors (g.comp (f.comp k)) := by
  obtain ⟨i,hi⟩ := h
  let j := Finsupp.linearCombination S (_root_.id : Y → Y)
  rw [show f = j.comp i from (LinearMap.ext hi).symm]
  exact factors_of_projective (i.comp k) (g.comp j)

theorem selected_factor (law : inductionLaw p)
    (k : K →* H) (l : K →* H') (hk : Function.Injective k) (hl : Function.Injective l)
    (r : H →* T) (s : H' →* T) (he : r.comp k = s.comp l)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (Y : Lat ℤ_[p] H') (Q : Subgroup H) (W : Subgroup H')
    (hq : Nat.card Q = p) (hw : Nat.card W = p)
    (cq : Q ≤ Subgroup.center H) (cw : W ≤ Subgroup.center H')
    (hne : Q ≤ k.range → W ≤ l.range → W.comap l ≠ Q.comap k)
    (hx : latProj (resLat X r.ker.subtype)) (hy : latProj (resLat Y s.ker.subtype))
    (sx : selectedComponents X Q) (sy : selectedComponents Y W)
    {f : Y.V →ₗ[ℤ_[p]] X.V} (hf : intertwines (resLat Y l) (resLat X k) f) :
    factors (groupMap hf) := by
  obtain ⟨I,_,A,i,hi,ia,na,u,hu,eu,du⟩ := sx
  obtain ⟨J,_,B,j,hj,ib,nb,v,hv,ev,dv⟩ := sy
  have hi' (a) : intertwines (resLat (A a) k) (resLat X k) (i a) := fun g => hi a (k g)
  have hu' (a) : intertwines (resLat X k) (resLat (A a) k) (u a) := fun g => hu a (k g)
  have hj' (b) : intertwines (resLat (B b) l) (resLat Y l) (j b) := fun g => hj b (l g)
  have hv' (b) : intertwines (resLat Y l) (resLat (B b) l) (v b) := fun g => hv b (l g)
  have hAB (a b) := eqv_comp (hu' a) (eqv_comp hf (hj' b))
  let F (a b) := (groupMap (hi' a)).comp ((groupMap (hAB a b)).comp (groupMap (hv' b)))
  have fact (a b) : factors (F a b) := by
    have hA : latProj (resLat (A a) r.ker.subtype) :=
      proj_retract hx (i a) (u a) (fun g => hi a g.val) (fun g => hu a g.val) (eu a)
    have hB : latProj (resLat (B b) s.ker.subtype) :=
      proj_retract hy (j b) (v b) (fun g => hj b g.val) (fun g => hv b g.val) (ev b)
    exact compose_factors (common_factor law k l hk hl r s he t ht (A a) (B b) Q W hq hw cq cw
      hne hA hB (ia a) (ib b) (na a) (nb b) (hAB a b)) _ _
  have eq : groupMap hf = ∑ a, ∑ b, F a b := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply]
    change f x = ∑ a, ∑ b, i a (u a (f (j b (v b x))))
    simp only [← map_sum,du]
    exact congrArg f (dv x).symm
  rw [eq]
  exact sum_factors _ (fun a => sum_factors _ (fact a))

end PrimeOrder
