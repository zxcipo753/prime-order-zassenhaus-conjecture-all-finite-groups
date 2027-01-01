module
public import PrimeOrder.Wheel

@[expose] public section
noncomputable section
open Function Finset
namespace PrimeOrder

variable {W I R : Type*} [CommGroup W] [Fintype W] [LinearOrder I] [Fintype I] [CommRing R]

omit [LinearOrder I] [CommGroup W] [Fintype W] in
theorem weight_bound (t : I → Cell W) : weight level t ≤ Fintype.card I * 2 := by
  have h (i : I) : level (t i) ≤ 2 := by rcases t i with _|⟨_|_,w⟩ <;> simp [level]
  simpa [weight] using (sum_le_sum (s := univ) (g := fun _ => 2) fun i _ => h i)

omit [LinearOrder I] [CommGroup W] [Fintype W] in
theorem full_weight (t : I → Cell W) (ht : ∀ i, level (t i) = 2) :
    weight level t = Fintype.card I * 2 := by simp [weight,ht]

omit [LinearOrder I] [CommGroup W] [Fintype W] in
theorem empty_weight (t : I → Cell W) :
    weight level t = 0 ↔ t = fun _ => none := by
  constructor
  · intro h
    funext i
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (level (t j)))).mp h i (mem_univ _)
    rcases e : t i with _|⟨_|_,w⟩ <;> simp [e,level] at he ⊢
  · rintro rfl; simp [weight,level]

def apex (I W : Type*) [One W] : I → Cell W := fun _ => some (true,1)

open scoped Classical in
def topChain (I W : Type*) [Fintype I] (a : R) (t : I → Cell W) : R :=
  if ∀ i, level (t i) = 2 then a else 0

theorem total_degree (v : W) {n : ℕ} {x : (I → Cell W) → R}
    (hx : x ∈ layer R I level (n+1)) :
    totalBoundary I level (wheel R v) x ∈ layer R I level n := by
  unfold totalBoundary
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => slot_degree (wheel_degree R v) i hx rfl

theorem reduce_factors (v : W) (hv : orderOf v = Fintype.card W) {n : ℕ}
    {x : (I → Cell W) → R} (hx : x ∈ layer R I level n)
    (hz : totalBoundary I level (wheel R v) x = 0) (s : Finset I) :
    ∃ y ∈ layer R I level (n+1), ∀ t : I → Cell W,
      (x - totalBoundary I level (wheel R v) y) t =
        if ∀ i ∈ s, level (t i) = 2 then x (fun i => if i ∈ s then some (true,1) else t i) else 0 := by
  let D := totalBoundary I level (wheel R v)
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,he⟩ := ih
    let z := x - D y
    have hzm : z ∈ layer R I level n := Submodule.sub_mem _ hx (total_degree _ hy)
    have hzz : D z = 0 := by
      unfold z D
      rw [map_sub,hz,total_square (wheel_degree R v) (wheel_square v),sub_zero]
    let k := slot level (retractCell (R := R) v hv) i z
    have hk : k ∈ layer R I level (n+1) := slot_degree (retract_degree R v hv) i hzm rfl
    refine ⟨y+k,Submodule.add_mem _ hy hk,fun t => ?_⟩
    rw [map_add,← sub_sub,Pi.sub_apply]
    have hw := slot_homotopy (wheel_degree R v) (retract_degree R v hv) i z hzz t
    rw [wheel_homotopy,update_eq_self] at hw
    change z t - D k t = _
    rw [hw,sub_sub_cancel]
    by_cases ht : level (t i) = 2
    · rw [ite_eq_left ht]
      unfold z D
      rw [he]
      have cond : (∀ j ∈ s, level (update t i (some (true,1)) j) = 2) ↔
          ∀ j ∈ s, level (t j) = 2 := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      have eq : (fun j => if j ∈ s then some (true,(1 : W)) else update t i (some (true,1)) j) =
          (fun j => if j ∈ insert i s then some (true,1) else t j) := by
        funext j
        by_cases e : j = i <;> simp [e]
      simp only [forall_mem_insert,cond,ht,true_and,eq]
    · simp [ht]

theorem tensor_exact (v : W) (hv : orderOf v = Fintype.card W) (n : ℕ)
    (hn : n < Fintype.card I * 2) (x : (I → Cell W) → R) (hx : x ∈ layer R I level n) :
    totalBoundary I level (wheel R v) x = 0 ↔
    ∃ y ∈ layer R I level (n+1), totalBoundary I level (wheel R v) y = x := by
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := reduce_factors v hv hx hz univ
    refine ⟨y,hy,Eq.symm (sub_eq_zero.mp ?_)⟩
    funext t
    have h0 : x (apex I W) = 0 := hx _ ((full_weight _ fun _ => rfl).trans_ne hn.ne')
    simp [he, show x (fun _ => some (true,(1 : W))) = 0 from h0]
  · rintro ⟨y,_,rfl⟩
    exact total_square (wheel_degree R v) (wheel_square v) _

theorem tensor_top (v : W) (hv : orderOf v = Fintype.card W)
    (x : (I → Cell W) → R) (hx : x ∈ layer R I level (Fintype.card I * 2)) :
    totalBoundary I level (wheel R v) x = 0 ↔ ∃ a : R, topChain I W a = x := by
  classical
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := reduce_factors v hv hx hz univ
    have hy0 : y = 0 := by
      funext t; exact hy t (Nat.ne_of_lt (Nat.lt_succ_of_le (weight_bound t)))
    refine ⟨x (apex I W),?_⟩
    funext t
    unfold topChain apex
    simpa [hy0] using (he t).symm
  · rintro ⟨a,rfl⟩
    unfold totalBoundary
    rw [LinearMap.sum_apply]
    apply sum_eq_zero
    intro i _
    funext t
    rw [slot_apply]
    have h1 (w : W) : topChain I W a (update t i (some (false,w))) = 0 := by
      have hn : ¬∀ j, level (update t i (some (false,w)) j) = 2 :=
        fun h => by simpa [level] using h i
      simp [topChain,hn]
    have h2 (w : W) : topChain I W a (update t i (some (true,w))) =
        if ∀ j, j ≠ i → level (t j) = 2 then a else 0 := by
      have h : (∀ j, level (update t i (some (true,w)) j) = 2) ↔ ∀ j, j ≠ i → level (t j) = 2 := by
        constructor
        · exact fun h j hj => by simpa [hj] using h j
        · intro h j; by_cases e : j = i
          · simp [e,level]
          · simpa [e] using h j e
      simp only [topChain,h]
    rcases e : t i with _|⟨_|_,w⟩ <;> simp [wheel,h1,h2]

end PrimeOrder
