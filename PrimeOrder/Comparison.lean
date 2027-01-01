module
public import PrimeOrder.Stable

@[expose] public section
noncomputable section
open LinearMap
namespace PrimeOrder

variable {S : Type*} [Ring S]

theorem comparison_unique (U V : ℕ → Type*) [∀ n, AddCommGroup (U n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module S (U n)] [∀ n, Module S (V n)]
    (d : ℕ) (hd : 0 < d) (du : ∀ i, U (i+1) →ₗ[S] U i) (dv : ∀ i, V (i+1) →ₗ[S] V i)
    (proj : ∀ i, i < d → Module.Projective S (U (i+1)))
    (complex : ∀ i, i < d → ∀ x, du i (du (i+1) x) = 0)
    (exactV : ∀ i, i < d → (dv (i+1)).range = (dv i).ker)
    (inj : Function.Injective (dv d))
    (f g : ∀ i, U i →ₗ[S] V i) (h0 : f 0 = g 0)
    (hf : ∀ i ≤ d, ∀ x, dv i (f (i+1) x) = f i (du i x))
    (hg : ∀ i ≤ d, ∀ x, dv i (g (i+1) x) = g i (du i x)) :
    Module.Projective S (U d) ∧
    ∃ t : U d →ₗ[S] V (d+1), f (d+1) - g (d+1) = t.comp (du d) := by
  let b (i : ℕ) := f i - g i
  have hb (i : ℕ) (hi : i ≤ d) (x : U (i+1)) :
      dv i (b (i+1) x) = b i (du i x) := by
    simp only [b, LinearMap.sub_apply, map_sub, hf i hi, hg i hi]
  have step (i : ℕ) (hi : i ≤ d) :
      ∃ t : U i →ₗ[S] V (i+1), ∀ x, dv i (t (du i x)) = b i (du i x) := by
    induction i with
    | zero => exact ⟨0, by simp [b,h0]⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih (by omega)
      have := proj i hi
      let a := b (i+1) - t.comp (du i)
      have ha (x) : a x ∈ (dv (i+1)).range := by
        rw [exactV i hi, mem_ker]
        change dv i (b (i+1) x - t (du i x)) = 0
        rw [map_sub,hb i (by omega),ht,sub_self]
      obtain ⟨u,hu⟩ := Module.projective_lifting_property (dv (i+1)).rangeRestrict
        (a.codRestrict _ ha) (range_eq_top.mp (dv (i+1)).range_rangeRestrict)
      refine ⟨u, fun x => ?_⟩
      have hu' (y) : dv (i+1) (u y) = a y :=
        congrArg Subtype.val (DFunLike.congr_fun hu y)
      unfold a at hu'
      rw [hu', LinearMap.sub_apply, comp_apply, complex i hi, map_zero, sub_zero]
  obtain ⟨t,ht⟩ := step d le_rfl
  constructor
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact hk.symm ▸ proj k (by omega)
  · refine ⟨t, LinearMap.ext fun x => inj ?_⟩
    exact (hb d le_rfl x).trans (ht x).symm

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module S X] [Module S Y]

def factors (f : X →ₗ[S] Y) : Prop :=
  ∃ i : X →ₗ[S] (Y →₀ S), ∀ x, Finsupp.linearCombination S (id : Y → Y) (i x) = f x

theorem factors_of_projective {P : Type*} [AddCommGroup P] [Module S P] [Module.Projective S P]
    (i : X →ₗ[S] P) (j : P →ₗ[S] Y) : factors (j.comp i) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination S (id : Y → Y)) j
    (Finsupp.linearCombination_surjective _ Function.surjective_id)
  exact ⟨s.comp i,fun x => DFunLike.congr_fun hs (i x)⟩

theorem factors_comp {Z : Type*} [AddCommGroup Z] [Module S Z] (f : X →ₗ[S] Y)
    (h : factors f) (g : Y →ₗ[S] Z) (k : X →ₗ[S] X) : factors (g.comp (f.comp k)) := by
  obtain ⟨i,hi⟩ := h
  let j := Finsupp.linearCombination S (id : Y → Y)
  have he : f = j.comp i := LinearMap.ext fun x => (hi x).symm
  rw [he]
  exact factors_of_projective (i.comp k) (g.comp j)

theorem factors_add {f g : X →ₗ[S] Y} (hf : factors f) (hg : factors g) : factors (f+g) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun x => by rw [LinearMap.add_apply,map_add,hi,hj,LinearMap.add_apply]⟩

theorem projective_of_factor_unit (a : (Module.End S X)ˣ) (ha : factors a.val) :
    Module.Projective S X := by
  obtain ⟨i,hi⟩ := ha
  apply Module.Projective.of_split i
    ((↑a⁻¹ : Module.End S X).comp (Finsupp.linearCombination S (id : X → X)))
  apply LinearMap.ext
  intro x
  rw [comp_apply,comp_apply,hi,← Module.End.mul_apply,Units.inv_mul]
  rfl

theorem stable_separation (f : X →ₗ[S] Y) (a : Module.End S Y) (b c : Module.End S X)
    (hn : ∃ m : ℕ, factors (a^m)) (hu : factors (1 - b*c))
    (he : factors (f.comp b - a.comp f)) : factors f := by
  have step : factors (f - a.comp (f.comp c)) := by
    have h₁ := factors_comp _ hu f LinearMap.id
    have h₂ := factors_comp _ he LinearMap.id c
    convert factors_add h₁ h₂ using 1
    apply LinearMap.ext
    intro x
    change f x - a (f (c x)) = f (x - b (c x)) + (f (b (c x)) - a (f (c x)))
    rw [map_sub]
    abel
  obtain ⟨m,hm⟩ := hn
  suffices ∀ n : ℕ, factors ((a^n).comp f) → factors f by
    obtain ⟨i,hi⟩ := hm
    have hj : a^m = (Finsupp.linearCombination S (id : Y → Y)).comp i :=
      LinearMap.ext fun x => (hi x).symm
    exact this m (by rw [hj]; exact factors_of_projective (i.comp f) (Finsupp.linearCombination S (id : Y → Y)))
  intro n
  induction n with
  | zero => rw [pow_zero]; exact fun h => h
  | succ n ih =>
    intro h
    apply ih
    have h₁ := factors_comp _ step (a^n) LinearMap.id
    have h₂ := factors_comp _ h LinearMap.id c
    convert factors_add h₁ h₂ using 1
    apply LinearMap.ext
    intro x
    change (a^n) (f x) = (a^n) (f x - a (f (c x))) + (a^(n+1)) (f (c x))
    rw [map_sub,pow_succ,Module.End.mul_apply,sub_add_cancel]

end PrimeOrder
