module
public import PrimeOrder.Signs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Finset Function

namespace PrimeOrder

variable {I C R : Type*} [LinearOrder I] [Fintype I] [CommRing R]

def bits (d : C → ℕ) (t : I → C) : I → ZMod 2 := fun i => d (t i)

def weight (d : C → ℕ) (t : I → C) : ℕ := ∑ i, d (t i)

def layer (R : Type*) [CommRing R] (I : Type*) [Fintype I] (d : C → ℕ) (n : ℕ) :
    Submodule R ((I → C) → R) where
  carrier := {x | ∀ t, weight d t ≠ n → x t = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro a b ha hb t ht; rw [Pi.add_apply,ha _ ht,hb _ ht,add_zero]
  smul_mem' := by intro a b hb t ht; rw [Pi.smul_apply,hb _ ht,smul_zero]

def slot (d : C → ℕ) (F : Module.End R (C → R)) (i : I) : Module.End R ((I → C) → R) where
  toFun x t := paritySign R (initialBits (bits d t) i) * F (fun b => x (update t i b)) (t i)
  map_add' x y := by
    funext t
    change _ * F ((fun b => x (update t i b)) + fun b => y (update t i b)) _ = _
    rw [map_add,Pi.add_apply,mul_add]
    rfl
  map_smul' a x := by
    funext t
    change _ * F (a • fun b => x (update t i b)) _ = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rfl

theorem slot_apply (d : C → ℕ) (F : Module.End R (C → R)) (i : I) (x : (I → C) → R)
    (t : I → C) : slot d F i x t =
    paritySign R (initialBits (bits d t) i) * F (fun b => x (update t i b)) (t i) := rfl

omit [Fintype I] in
theorem bits_update (d : C → ℕ) (t : I → C) (i : I) (b : C) :
    bits d (update t i b) = update (bits d t) i (d b : ZMod 2) :=
  comp_update (fun c => (d c : ZMod 2)) t i b

theorem weight_update (d : C → ℕ) (t : I → C) (i : I) (b : C) :
    weight d (update t i b) + d (t i) = weight d t + d b := by
  unfold weight
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => d (t j)) (mem_univ i),
    update_self,add_right_comm]
  congr 2
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem slot_twice (d : C → ℕ) (F G : Module.End R (C → R)) (i : I) (x : (I → C) → R)
    (t : I → C) : slot d F i (slot d G i x) t = F (G (fun b => x (update t i b))) (t i) := by
  have e : (fun b => slot d G i x (update t i b)) =
      paritySign R (initialBits (bits d t) i) • G (fun b => x (update t i b)) := by
    funext b
    rw [slot_apply,bits_update,initial_change,show prior i i = 0 by simp [prior],
      zero_mul,add_zero,update_self]
    simp only [update_idem,Pi.smul_apply,smul_eq_mul]
  rw [slot_apply,e,map_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,← sign_add,bit_double]
  simp [paritySign]

variable [Fintype C]

def entry (F : Module.End R (C → R)) (a b : C) := F (Pi.basisFun R C b) a

theorem expand_entry (F : Module.End R (C → R)) (a : C) (x : C → R) :
    F x a = ∑ b, entry F a b * x b := by
  conv => lhs; rw [← (Pi.basisFun R C).sum_repr x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.basisFun_repr,entry]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def changes (d : C → ℕ) (F : Module.End R (C → R)) (r s : ℕ) : Prop :=
  ∀ a b, entry F a b ≠ 0 → d b + r = d a + s

theorem slot_degree {d : C → ℕ} {F : Module.End R (C → R)} {r s n m : ℕ}
    (hF : changes d F r s) (i : I) {x : (I → C) → R} (hx : x ∈ layer R I d n)
    (hm : n + r = m + s) : slot d F i x ∈ layer R I d m := by
  intro t ht
  rw [slot_apply,expand_entry]
  suffices (∑ b, entry F (t i) b * x (update t i b)) = 0 by rw [this,mul_zero]
  apply sum_eq_zero
  intro b _
  by_cases h : entry F (t i) b = 0
  · rw [h,zero_mul]
  have := hF _ _ h
  have hw := weight_update d t i b
  rw [hx _ (by omega),mul_zero]

theorem slot_pair {d : C → ℕ} {F G : Module.End R (C → R)} {r s : ℕ}
    (hF : changes d F r s) (hrs : r+s = 1) {i j : I} (h : i ≠ j)
    (t : I → C) (x : (I → C) → R) :
    slot d F i (slot d G j x) t =
      ∑ b, ∑ c, paritySign R (initialBits (bits d t) i + (initialBits (bits d t) j + prior j i)) *
        entry F (t i) b * entry G (t j) c * x (update (update t i b) j c) := by
  rw [slot_apply,expand_entry,mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hb : entry F (t i) b = 0
  · simp [hb]
  have hc : bits d t i + (d b : ZMod 2) = 1 := by
    have := hF _ _ hb
    unfold bits
    rcases (show r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0 by omega) with ⟨_,_⟩|⟨_,_⟩
    · rw [show d b = d (t i) + 1 by omega,Nat.cast_add,Nat.cast_one,← add_assoc,bit_double,zero_add]
    · rw [show d (t i) = d b + 1 by omega,Nat.cast_add,Nat.cast_one,add_right_comm,bit_double,zero_add]
  rw [slot_apply,bits_update,initial_change,hc,mul_one,update_of_ne h.symm,expand_entry,
    mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [sign_add R (initialBits (bits d t) i)]
  ring

theorem slot_anti {d : C → ℕ} {F G : Module.End R (C → R)} {r s a b : ℕ}
    (hF : changes d F r s) (hrs : r+s = 1) (hG : changes d G a b) (hab : a+b = 1)
    {i j : I} (h : i ≠ j) (x : (I → C) → R) :
    slot d F i (slot d G j x) = -slot d G j (slot d F i x) := by
  funext t
  rw [Pi.neg_apply,slot_pair hF hrs h,slot_pair hG hab h.symm,sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  rw [update_comm h]
  simp only [sign_add]
  rcases lt_or_gt_of_ne h with l|l <;>
    simp only [prior, l, l.not_gt, ite_true, ite_false, show paritySign R 1 = -1 by simp [paritySign],
      show paritySign R 0 = 1 by simp [paritySign]] <;> ring

def totalBoundary (I : Type*) [LinearOrder I] [Fintype I] (d : C → ℕ)
    (F : Module.End R (C → R)) : Module.End R ((I → C) → R) := ∑ i, slot d F i

theorem total_square {d : C → ℕ} {F : Module.End R (C → R)}
    (hF : changes d F 0 1) (h : ∀ x, F (F x) = 0) (x : (I → C) → R) :
    totalBoundary I d F (totalBoundary I d F x) = 0 := by
  unfold totalBoundary
  simp only [LinearMap.sum_apply,map_sum]
  rw [sum_comm,← Fintype.sum_prod_type' (fun i j => slot d F i (slot d F j x))]
  have diag (i : I) : slot d F i (slot d F i x) = 0 := by
    funext t; rw [slot_twice,h]; rfl
  apply sum_involution (fun a _ => Prod.swap a)
  · rintro ⟨i,j⟩ _
    change slot d F i (slot d F j x) + slot d F j (slot d F i x) = 0
    by_cases e : i = j
    · subst j; rw [diag,zero_add]
    · rw [slot_anti hF rfl hF rfl e,neg_add_cancel]
  · rintro ⟨i,j⟩ _ hn he
    have : j = i := congrArg Prod.fst he
    subst j; exact hn (diag i)
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => rfl

theorem slot_homotopy {d : C → ℕ} {F H : Module.End R (C → R)}
    (hf : changes d F 0 1) (hh : changes d H 1 0) (i : I) (x : (I → C) → R)
    (hx : totalBoundary I d F x = 0) (t : I → C) :
    totalBoundary I d F (slot d H i x) t =
      (F (H fun b => x (update t i b)) + H (F fun b => x (update t i b))) (t i) := by
  have eq : totalBoundary I d F (slot d H i x) + slot d H i (totalBoundary I d F x) =
      slot d F i (slot d H i x) + slot d H i (slot d F i x) := by
    unfold totalBoundary
    simp only [LinearMap.sum_apply,map_sum,← sum_add_distrib]
    exact Fintype.sum_eq_single i fun j hj => by
      rw [slot_anti hf rfl hh rfl hj,neg_add_cancel]
  rw [hx,map_zero,add_zero] at eq
  rw [eq,Pi.add_apply,slot_twice,slot_twice,Pi.add_apply]

end PrimeOrder
