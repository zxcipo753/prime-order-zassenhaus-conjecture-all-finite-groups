module
public import PrimeOrder.Rotation
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Abel

@[expose] public section

open Finset

namespace PrimeOrder

variable {A R : Type*} [Ring A] [CommRing R]

def transfer (σ : A →+* A) (r : ℕ) (a : A) : A := ∑ i ∈ range r, (σ ^ i) a

theorem step_left (σ : A →+* A) (i : ℕ) (a : A) :
    (σ ^ (i+1)) a = σ ((σ ^ i) a) := by rw [pow_succ']; rfl

theorem step_right (σ : A →+* A) (i : ℕ) (a : A) :
    (σ ^ (i+1)) a = (σ ^ i) (σ a) := by rw [pow_succ]; rfl

theorem transfer_diff (σ : A →+* A) (r : ℕ) (a : A) :
    σ (transfer σ r a) - transfer σ r a = (σ ^ r) a - a := by
  unfold transfer
  rw [map_sum, ← sum_sub_distrib]
  simp_rw [← step_left]
  exact sum_range_sub (fun i => (σ ^ i) a) r

theorem transfer_comp (σ : A →+* A) (m p : ℕ) (a : A) :
    transfer (σ ^ m) p (transfer σ m a) = transfer σ (m*p) a := by
  induction p with
  | zero => simp [transfer]
  | succ p ih =>
    unfold transfer at ih ⊢
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add, map_sum, ← pow_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    rfl

theorem cyclic_difference (τ : A →+* A) (p : ℕ)
    (D h : A) (hd : transfer τ p D = 1) (hh : transfer τ p h = 0) :
    ∃ E, τ E - E = h := by
  let F (i : ℕ) := transfer τ i h * (τ ^ i) D
  have hz : F p = F 0 := by simp [F, hh, show transfer τ 0 h = 0 by simp [transfer]]
  have step (i : ℕ) : τ (F i) = F (i+1) - h * τ ((τ ^ i) D) := by
    have he : τ (transfer τ i h) = transfer τ (i+1) h - h := by
      unfold transfer
      rw [sum_range_succ', map_sum]
      simp_rw [← step_left]
      exact (add_sub_cancel_right _ _).symm
    unfold F
    rw [map_mul, he, step_left, sub_mul]
  refine ⟨-(∑ i ∈ range p, F i), ?_⟩
  rw [map_neg, map_sum, neg_sub_neg, ← sum_sub_distrib]
  have he (i : ℕ) : F i - τ (F i) = (F i - F (i+1)) + h * τ ((τ ^ i) D) := by
    rw [step]
    abel
  simp_rw [he]
  rw [sum_add_distrib, sum_range_sub', hz, sub_self, zero_add, ← mul_sum, ← map_sum,
    show ∑ i ∈ range p, (τ ^ i) D = 1 from hd, map_one, mul_one]

theorem transfer_lift (σ : A →+* A) {m p : ℕ}
    (D : A) (hd : transfer (σ ^ m) p D = 1) :
    ∃ E B, σ B = B ∧ transfer σ (m*p) E = 1 - p • B := by
  have h0 : transfer (σ ^ m) p (σ D - D) = 0 := by
    have he (i : ℕ) : ((σ ^ m)^i) (σ D) = σ (((σ ^ m)^i) D) := by
      rw [← pow_mul, ← step_right, step_left]
    unfold transfer at hd ⊢
    simp_rw [map_sub, he]
    rw [sum_sub_distrib, ← map_sum, hd, map_one, sub_self]
  obtain ⟨E,hE⟩ := cyclic_difference (σ ^ m) p D _ hd h0
  let B := D - transfer σ m E
  have hb : σ B = B := by
    unfold B
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hE, transfer_diff]
  refine ⟨E, B, hb, ?_⟩
  have hb' (i : ℕ) : ((σ ^ m)^i) B = B := by
    rw [← pow_mul, RingHom.coe_pow]
    exact Function.iterate_fixed hb _
  have h : transfer (σ ^ m) p B = p • B := by simp [transfer, hb']
  rw [← h, ← transfer_comp, ← hd]
  unfold B transfer
  simp only [map_sub, sum_sub_distrib, sub_sub_cancel]

theorem transfer_approx (σ : A →+* A) {m p : ℕ}
    (D : A) (hd : transfer (σ ^ m) p D = 1) (k : ℕ) :
    ∃ E B, transfer σ (m*p) E = 1 - (p^k) • B := by
  obtain ⟨E,B,hb,he⟩ := transfer_lift σ D hd
  let Y := ∑ i ∈ range k, (p • B)^i
  have hy : σ Y = Y := by simp [Y, map_sum, map_pow, hb]
  have hy' (i : ℕ) : (σ^i) Y = Y := by rw [RingHom.coe_pow]; exact Function.iterate_fixed hy _
  refine ⟨Y * E, B^k, ?_⟩
  have ht : transfer σ (m*p) (Y * E) = Y * transfer σ (m*p) E := by
    simp only [transfer, map_mul, hy', mul_sum]
  rw [ht, he, ← smul_pow]
  exact geom_sum_mul_neg _ _

theorem transfer_power_dvd (σ : A →+* A) {N p : ℕ} [NeZero N] (hs : σ ^ N = 1)
    (hp : 0 < p) (hN : p ∣ N) (t : A →+ R) (ht : ∀ x y, t (x * y) = t (y * σ x))
    (E : A) (k : ℕ) : (p : R) ^ (k+1) ∣ t ((transfer σ N E) ^ (p^k)) := by
  let a (i : ZMod N) := (σ ^ i.val) E
  have hs' : (∑ i, a i) = transfer σ N E := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact Fin.sum_univ_eq_sum_range (fun i => (σ ^ i) E) _
  rw [← hs']
  apply twisted_power_dvd hp hN
  intro i y
  have hi : a (i+1) = σ (a i) := by
    unfold a
    rw [← step_left, show (i+1).val = (i.val+1) % N by
      simpa using ZMod.val_natCast N (i.val+1)]
    have le := i.val_lt
    rcases (Nat.succ_le_of_lt le).eq_or_lt with h|h
    · rw [Nat.succ_eq_add_one] at h
      rw [h, Nat.mod_self, pow_zero, hs]
    · rw [Nat.mod_eq_of_lt h]
  rw [hi, ht]

theorem cyclic_vanishing (σ : A →+* A) {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hs : σ ^ (m*p) = 1) (D : A) (hd : transfer (σ ^ m) p D = 1)
    (t : A →+ R) (ht : ∀ x y, t (x * y) = t (y * σ x))
    (sep : ∀ z : R, (∀ k : ℕ, (p : R)^k ∣ z) → z = 0) : t 1 = 0 := by
  have : NeZero (m*p) := ⟨(Nat.mul_pos hm hp).ne'⟩
  apply sep
  intro k
  obtain ⟨E,B,hE⟩ := transfer_approx σ D hd k
  let C := transfer σ (m*p) E
  have h₁ : (p : R)^k ∣ t (C ^ (p^k)) :=
    (pow_dvd_pow _ (Nat.le_succ k)).trans
      (transfer_power_dvd σ hs hp (dvd_mul_left _ _) t ht E k)
  have h₂ : (p : R)^k ∣ t 1 - t (C ^ (p^k)) := by
    rw [← map_sub, ← geom_sum_mul_neg, show 1 - C = (p^k) • B by unfold C; rw [hE, sub_sub_cancel],
      mul_smul_comm, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
    exact dvd_mul_right _ _
  exact (dvd_sub_left h₁).mp h₂

end PrimeOrder
