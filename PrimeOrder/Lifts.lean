module
public import PrimeOrder.Comparison

@[expose] public section
noncomputable section
open LinearMap Function
namespace PrimeOrder

variable {S : Type*} [Ring S]
    (U V : ℕ → Type*) [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    [∀ n, Module S (U n)] [∀ n, Module S (V n)]
    (d : ℕ) (du : ∀ i, U (i+1) →ₗ[S] U i) (dv : ∀ i, V (i+1) →ₗ[S] V i)

theorem comparison_exists
    (proj : ∀ i, i < d → Module.Projective S (U (i+1)))
    (complex : ∀ i, i < d → ∀ x, du i (du (i+1) x) = 0)
    (exactV : ∀ i, i < d → (dv (i+1)).range = (dv i).ker)
    (surj : Surjective (dv 0)) (inj : Injective (dv d)) (c : U 0 →ₗ[S] V 0) :
    ∃ f : ∀ i, U i →ₗ[S] V i, f 0 = c ∧
      ∀ i ≤ d, ∀ x, dv i (f (i+1) x) = f i (du i x) := by
  have step (i : ℕ) (hi : i ≤ d) (a : U (i+1) →ₗ[S] V i)
      (ha : ∀ x, a x ∈ (dv i).range) :
      ∃ b : U (i+1) →ₗ[S] V (i+1), ∀ x, dv i (b x) = a x := by
    let r := a.codRestrict _ ha
    rcases hi.eq_or_lt with h|h
    · subst i
      exact ⟨(LinearEquiv.ofInjective _ inj).symm.toLinearMap.comp r,
        fun x => LinearEquiv.ofInjective_symm_apply _ (h := inj) (r x)⟩
    have := proj i h
    obtain ⟨b,hb⟩ := Module.projective_lifting_property (dv i).rangeRestrict r
      (range_eq_top.mp (dv i).range_rangeRestrict)
    exact ⟨b,fun x => congrArg Subtype.val (DFunLike.congr_fun hb x)⟩
  have aux (n : ℕ) (hn : n ≤ d+1) :
      ∃ f : ∀ i, U i →ₗ[S] V i, f 0 = c ∧
        ∀ i < n, ∀ x, dv i (f (i+1) x) = f i (du i x) := by
    induction n with
    | zero =>
      refine ⟨update (fun i => (0 : U i →ₗ[S] V i)) 0 c, update_self .., ?_⟩
      intro i hi
      omega
    | succ n ih =>
      obtain ⟨f,h0,hf⟩ := ih (by omega)
      have ha (x) : f n (du n x) ∈ (dv n).range := by
        cases n with
        | zero => exact surj _
        | succ m =>
          rw [exactV m (by omega), mem_ker, hf m (by omega), complex m (by omega), map_zero]
      obtain ⟨b,hb⟩ := step n (by omega) ((f n).comp (du n)) ha
      refine ⟨update f (n+1) b, by rw [update_of_ne (by omega : 0 ≠ n+1), h0], ?_⟩
      intro i hi x
      rw [update_of_ne (by omega : i ≠ n+1)]
      by_cases he : i = n
      · subst i
        rw [update_self]
        exact hb x
      rw [update_of_ne (by omega : i+1 ≠ n+1)]
      exact hf i (by omega) x
  obtain ⟨f,h0,hf⟩ := aux (d+1) le_rfl
  exact ⟨f,h0,fun i hi => hf i (by omega)⟩

theorem complex_of_exact
    (ex : ∀ i, i < d → (du (i+1)).range = (du i).ker) :
    ∀ i, i < d → ∀ x, du i (du (i+1) x) = 0 := by
  intro i hi x
  rw [← mem_ker, ← ex i hi]
  exact ⟨x,rfl⟩

theorem comparison_retract (hd : 0 < d)
    (proj : ∀ i, i < d → Module.Projective S (U (i+1)))
    (ex : ∀ i, i < d → (du (i+1)).range = (du i).ker)
    (inj : Injective (du d))
    (f : ∀ i, U i →ₗ[S] V i) (g : ∀ i, V i →ₗ[S] U i)
    (h0 : ∀ x, g 0 (f 0 x) = x)
    (hf : ∀ i ≤ d, ∀ x, dv i (f (i+1) x) = f i (du i x))
    (hg : ∀ i ≤ d, ∀ x, du i (g (i+1) x) = g i (dv i x)) :
    factors (LinearMap.id - (g (d+1)).comp (f (d+1))) := by
  obtain ⟨hp,r,hr⟩ := comparison_unique U U d hd du du proj (complex_of_exact U d du ex)
    ex inj (fun _ => LinearMap.id) (fun i => (g i).comp (f i))
    (LinearMap.ext fun x => (h0 x).symm) (fun _ _ _ => rfl)
    (fun i hi x => by rw [LinearMap.comp_apply, hg i hi, hf i hi, LinearMap.comp_apply])
  rw [hr]
  exact factors_of_projective _ _

theorem comparison_inverse (hd : 0 < d)
    (pu : ∀ i, i < d → Module.Projective S (U (i+1)))
    (pv : ∀ i, i < d → Module.Projective S (V (i+1)))
    (eu : ∀ i, i < d → (du (i+1)).range = (du i).ker)
    (ev : ∀ i, i < d → (dv (i+1)).range = (dv i).ker)
    (su : Surjective (du 0)) (iu : Injective (du d)) (iv : Injective (dv d))
    (f : ∀ i, U i →ₗ[S] V i) (h0 : Bijective (f 0))
    (hf : ∀ i ≤ d, ∀ x, dv i (f (i+1) x) = f i (du i x)) :
    ∃ g : ∀ i, V i →ₗ[S] U i, (∀ i ≤ d, ∀ x, du i (g (i+1) x) = g i (dv i x)) ∧
      factors (LinearMap.id - (g (d+1)).comp (f (d+1))) ∧
      factors (LinearMap.id - (f (d+1)).comp (g (d+1))) := by
  let e := LinearEquiv.ofBijective (f 0) h0
  obtain ⟨g,hg0,hg⟩ := comparison_exists V U d dv du pv (complex_of_exact V d dv ev)
    eu su iu e.symm.toLinearMap
  refine ⟨g,hg,comparison_retract U V d du dv hd pu eu iu f g ?_ hf hg,
    comparison_retract V U d dv du hd pv ev iv g f ?_ hg hf⟩
  · intro x
    rw [hg0]
    exact e.symm_apply_apply x
  · intro x
    rw [hg0]
    exact e.apply_symm_apply x

theorem comparison_section (hd : 0 < d)
    (proj : ∀ i, i < d → Module.Projective S (U (i+1)))
    (complex : ∀ i, i < d → ∀ x, du i (du (i+1) x) = 0)
    (ex : ∀ i, i < d → (dv (i+1)).range = (dv i).ker)
    (inj : Injective (dv d)) (s : V 0 →ₗ[S] V 1) (hs : ∀ x, dv 0 (s x) = x)
    (f : ∀ i, U i →ₗ[S] V i)
    (hf : ∀ i ≤ d, ∀ x, dv i (f (i+1) x) = f i (du i x)) :
    factors (f (d+1)) := by
  let g : ∀ i, U i →ₗ[S] V i
    | 0 => f 0
    | 1 => s.comp ((f 0).comp (du 0))
    | _+2 => 0
  have hg : ∀ i ≤ d, ∀ x, dv i (g (i+1) x) = g i (du i x) := by
    intro i _ x
    match i with
    | 0 => exact hs _
    | 1 => simp only [g, LinearMap.zero_apply, map_zero, LinearMap.comp_apply, complex 0 hd]
    | n+2 => simp only [g, LinearMap.zero_apply, map_zero]
  obtain ⟨hp,r,hr⟩ := comparison_unique U V d hd du dv proj complex ex inj f g rfl hf hg
  have hz : g (d+1) = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    subst d
    rfl
  rw [hz, sub_zero] at hr
  rw [hr]
  exact factors_of_projective _ _

theorem comparison_naturality (hd : 0 < d)
    (proj : ∀ i, i < d → Module.Projective S (U (i+1)))
    (complex : ∀ i, i < d → ∀ x, du i (du (i+1) x) = 0)
    (ex : ∀ i, i < d → (dv (i+1)).range = (dv i).ker) (inj : Injective (dv d))
    (A B : ℕ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module S (A n)] [∀ n, Module S (B n)]
    (da : ∀ i, A (i+1) →ₗ[S] A i) (db : ∀ i, B (i+1) →ₗ[S] B i)
    (r : ∀ i, U i →ₗ[S] A i) (s : ∀ i, A i →ₗ[S] V i)
    (t : ∀ i, U i →ₗ[S] B i) (w : ∀ i, B i →ₗ[S] V i)
    (hr : ∀ i ≤ d, ∀ x, da i (r (i+1) x) = r i (du i x))
    (hs : ∀ i ≤ d, ∀ x, dv i (s (i+1) x) = s i (da i x))
    (ht : ∀ i ≤ d, ∀ x, db i (t (i+1) x) = t i (du i x))
    (hw : ∀ i ≤ d, ∀ x, dv i (w (i+1) x) = w i (db i x))
    (h0 : ∀ x, s 0 (r 0 x) = w 0 (t 0 x)) :
    factors ((s (d+1)).comp (r (d+1)) - (w (d+1)).comp (t (d+1))) := by
  obtain ⟨hp,k,hk⟩ := comparison_unique U V d hd du dv proj complex ex inj
    (fun i => (s i).comp (r i)) (fun i => (w i).comp (t i)) (LinearMap.ext h0)
    (fun i hi x => by rw [LinearMap.comp_apply, hs i hi, hr i hi, LinearMap.comp_apply])
    (fun i hi x => by rw [LinearMap.comp_apply, hw i hi, ht i hi, LinearMap.comp_apply])
  rw [hk]
  exact factors_of_projective _ _

theorem comparison_identity (hd : 0 < d)
    (proj : ∀ i, i < d → Module.Projective S (U (i+1)))
    (ex : ∀ i, i < d → (du (i+1)).range = (du i).ker)
    (inj : Injective (du d)) (f : ∀ i, Module.End S (U i))
    (hf : ∀ i ≤ d, ∀ x, du i (f (i+1) x) = f i (du i x))
    (h0 : f 0 = LinearMap.id) : factors (f (d+1) - LinearMap.id) := by
  obtain ⟨hp,k,hk⟩ := comparison_unique U U d hd du du proj (complex_of_exact U d du ex)
    ex inj f (fun _ => LinearMap.id) h0 hf (fun _ _ _ => rfl)
  rw [hk]
  exact factors_of_projective _ _

end PrimeOrder
