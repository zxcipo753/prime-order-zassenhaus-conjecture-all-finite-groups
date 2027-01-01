module
public import PrimeOrder.Slots
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
open Function Finset

namespace PrimeOrder

abbrev Cell (W : Type*) := Option (Bool × W)

def level {W : Type*} : Cell W → ℕ
  | none => 0
  | some (false,_) => 1
  | some (true,_) => 2

variable {W R : Type*} [CommGroup W] [Fintype W] [CommRing R]

def wheel (R : Type*) [CommRing R] (v : W) : Module.End R (Cell W → R) where
  toFun x
    | none => ∑ w : W, x (some (false,w))
    | some (false,w) => x (some (true,v*w)) - x (some (true,w))
    | some (true,_) => 0
  map_add' x y := by
    funext a; rcases a with _|⟨_|_,w⟩ <;> simp [sum_add_distrib]; abel
  map_smul' r x := by
    funext a; rcases a with _|⟨_|_,w⟩ <;> simp [mul_sum,mul_sub]

theorem wheel_degree (R : Type*) [CommRing R] (v : W) : changes level (wheel R v) 0 1 := by
  classical
  intro a b
  rcases a with _|⟨_|_,w⟩ <;> rcases b with _|⟨_|_,u⟩ <;>
    simp [level,entry,wheel,Pi.basisFun_apply,Pi.single_apply]

theorem wheel_square (v : W) (x : Cell W → R) : wheel R v (wheel R v x) = 0 := by
  funext a
  rcases a with _|⟨_|_,w⟩
  · change (∑ w : W, (x (some (true,v*w)) - x (some (true,w)))) = 0
    rw [sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.mulLeft v) (fun w => x (some (true,w)))
  · exact sub_self _
  · rfl

def cycleIndex (v : W) (hv : orderOf v = Fintype.card W) : Fin (orderOf v) ≃ W :=
  Equiv.ofBijective (fun i => v ^ i.val) (by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
    exact ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h),hv⟩)

def integrate (v : W) (hv : orderOf v = Fintype.card W) : Module.End R (W → R) where
  toFun y w := ∑ i ∈ range ((cycleIndex v hv).symm w).val, y (v^i)
  map_add' x y := by funext w; simp [sum_add_distrib]
  map_smul' a y := by funext w; simp [mul_sum]

theorem integrate_step (v : W) (hv : orderOf v = Fintype.card W) (y : W → R)
    (hy : ∑ w, y w = 0) (w : W) : integrate v hv y (v*w) - integrate v hv y w = y w := by
  let e := cycleIndex v hv
  let i := (e.symm w).val
  have hi : i < orderOf v := (e.symm w).isLt
  have he : v^i = w := e.apply_symm_apply w
  have hs : integrate v hv y (v*w) = ∑ j ∈ range (i+1), y (v^j) := by
    by_cases hh : i+1 < orderOf v
    · have h : e ⟨i+1,hh⟩ = v*w := by change v^(i+1) = _; rw [pow_succ',he]
      change (∑ j ∈ range (e.symm (v*w)).val, y (v^j)) = _
      rw [← h,e.symm_apply_apply]
    · have h : i+1 = orderOf v := by omega
      have h0 : e ⟨0,orderOf_pos v⟩ = v*w := by
        change v^0 = _
        rw [pow_zero,← he,← pow_succ',h,pow_orderOf_eq_one]
      change (∑ j ∈ range (e.symm (v*w)).val, y (v^j)) = _
      rw [← h0,e.symm_apply_apply,h]
      change (∑ j ∈ range 0, y (v^j)) = _
      rw [sum_range_zero,← Fin.sum_univ_eq_sum_range]
      exact ((Equiv.sum_comp e y).trans hy).symm
  rw [hs,sum_range_succ,he]
  exact add_sub_cancel_left _ _

theorem integrate_diff (v : W) (hv : orderOf v = Fintype.card W) (x : W → R)
    (w : W) : integrate v hv (fun a => x (v*a) - x a) w = x w - x 1 := by
  have he : v^((cycleIndex v hv).symm w).val = w := (cycleIndex v hv).apply_symm_apply w
  have step (n : ℕ) : ∑ j ∈ range n, (x (v*v^j) - x (v^j)) = x (v^n) - x 1 := by
    induction n with
    | zero => simp
    | succ n h => rw [sum_range_succ,h,pow_succ']; abel
  exact (step _).trans (by rw [he])

open scoped Classical in
def retractCell (v : W) (hv : orderOf v = Fintype.card W) : Module.End R (Cell W → R) where
  toFun x
    | none => 0
    | some (false,w) => if w = 1 then x none else 0
    | some (true,w) => integrate v hv (fun a => x (some (false,a)) -
        if a = 1 then ∑ b : W, x (some (false,b)) else 0) w
  map_add' x y := by
    funext a
    rcases a with _|⟨_|_,w⟩
    · simp
    · by_cases h : w = 1 <;> simp [h]
    · simp only [integrate,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp [sum_add_distrib]; abel
  map_smul' r x := by
    funext a
    rcases a with _|⟨_|_,w⟩
    · simp
    · by_cases h : w = 1 <;> simp [h]
    · simp [integrate,mul_sum,mul_sub,mul_ite]

theorem retract_degree (R : Type*) [CommRing R] (v : W) (hv : orderOf v = Fintype.card W) :
    changes level (retractCell (R := R) v hv) 1 0 := by
  classical
  intro a b
  rcases a with _|⟨_|_,w⟩ <;> rcases b with _|⟨_|_,u⟩ <;>
    simp [level,entry,retractCell,integrate,Pi.basisFun_apply,Pi.single_apply]

theorem wheel_homotopy (v : W) (hv : orderOf v = Fintype.card W) (x : Cell W → R) (a : Cell W) :
    (wheel R v (retractCell v hv x) + retractCell v hv (wheel R v x)) a =
      x a - if level a = 2 then x (some (true,1)) else 0 := by
  classical
  rcases a with _|⟨_|_,w⟩
  · simp [wheel,retractCell,level]
  · let y : W → R := fun a => x (some (false,a)) -
        if a = 1 then ∑ b : W, x (some (false,b)) else 0
    have hy : ∑ a, y a = 0 := by simp [y,sum_sub_distrib]
    change (integrate v hv y (v*w) - integrate v hv y w) +
      (if w = 1 then ∑ b : W, x (some (false,b)) else 0) = _
    rw [integrate_step v hv y hy]
    simp [y,level]
  · have h : ∑ b : W, wheel R v x (some (false,b)) = 0 := congrFun (wheel_square v x) none
    rw [Pi.add_apply,show wheel R v (retractCell v hv x) (some (true,w)) = 0 from rfl,zero_add]
    simp only [retractCell,LinearMap.coe_mk,AddHom.coe_mk,h,ite_self,sub_zero,level,
      ite_true]
    exact integrate_diff v hv (fun t => x (some (true,t))) w

end PrimeOrder
