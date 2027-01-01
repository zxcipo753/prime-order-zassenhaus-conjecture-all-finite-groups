module
public import PrimeOrder.Conjugacy

@[expose] public section
noncomputable section

open Finset MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {G : Type*} [Group G] [Fintype G]

theorem aug_pow (w : MonoidAlgebra ℤ G) (k : ℕ) : aug (w^k) = aug w ^ k := by
  have e (v : MonoidAlgebra ℤ G) : aug v = lift ℤ ℤ G 1 v := by
    rw [lift_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [aug]
  rw [e, e, map_pow]

theorem trace_sum (g : G) (w : MonoidAlgebra ℤ G) :
    LinearMap.trace ℤ _ (action g w) = ∑ x : G, w.coeff (x⁻¹*g*x) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℤ (basis G ℤ), Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (of ℤ G g⁻¹ * single i 1 * w).coeff i = _
  simp [of_apply, mul_assoc]

theorem conjugate_root_count (g x : G) (m : ℕ) (w : MonoidAlgebra ℤ G) :
    (∑ s : G, if s^m = g then w.coeff (x⁻¹*s*x) else 0) =
    ∑ y : G, if y^m = x⁻¹*g*x then w.coeff y else 0 := by
  apply Fintype.sum_equiv ((Equiv.mulLeft x⁻¹).trans (Equiv.mulRight x))
  intro s
  change _ = if (x⁻¹*s*x)^m = x⁻¹*g*x then w.coeff (x⁻¹*s*x) else 0
  have e : (x⁻¹*s*x)^m = x⁻¹*s^m*x := by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ,h,pow_succ]; group
  simp [e]

theorem root_trace (g : G) (m : ℕ) (w : MonoidAlgebra ℤ G) :
    (∑ s : G, if s^m = g then LinearMap.trace ℤ _ (action s w) else 0) =
    (centralSize g : ℤ) * fibre g m w := by
  let v := ∑ y : G, single (y^m) (w.coeff y)
  have hv : epsilon g v = fibre g m w := by
    unfold v
    have e (f : G → MonoidAlgebra ℤ G) : epsilon g (∑ y, f y) = ∑ y, epsilon g (f y) := by
      simp only [epsilon, coeff_sum, Finsupp.finsetSum_apply]
      rw [sum_comm]
    rw [e]
    simp only [epsilon_single, fibre]
  rw [← hv, ← trace_action, trace_sum]
  simp_rw [trace_sum, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [conjugate_root_count]
  simp only [v, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]

def diagonalTrace (g : G) (m d : ℕ) (w : MonoidAlgebra ℤ G) : ℤ :=
  ∑ s : G, if (∃ j : ℕ, j % d = m % d ∧ s ^ j = g)
    then LinearMap.trace ℤ _ (action s w) else 0

theorem diagonal_fibre (g : G) (m : ℕ) {d : ℕ} (hd : 0 < d)
    (w : MonoidAlgebra ℤ G) (hw : w ^ d = 1) :
    diagonalTrace g m d w = (centralSize g : ℤ) * fibre g m w := by
  rw [← root_trace, diagonalTrace]
  apply sum_congr rfl
  intro s _
  by_cases hs : orderOf s ∣ d
  · have hp : s ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp hs
    have modpow (j : ℕ) : s ^ j = s ^ (j % d) := by
      calc
        _ = s ^ (j % d + d * (j/d)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]
    have e : (∃ j : ℕ, j % d = m % d ∧ s ^ j = g) ↔ s^m = g := by
      refine ⟨?_,fun h => ⟨m,rfl,h⟩⟩
      rintro ⟨j,hj,rfl⟩
      rw [modpow m, modpow j, hj]
    simp only [e]
  · simp [trace_action, support s w hd hw hs]

theorem unsupported_fibre (g : G) (m p : ℕ) (w : MonoidAlgebra ℤ G)
    (hd : 0 < m*p) (hw : w ^ (m*p) = 1) (hg : g^p ≠ 1) : fibre g m w = 0 := by
  rw [fibre_classes]
  apply sum_eq_zero
  intro C _
  split
  · next h =>
      have hn : ¬orderOf (rep C) ∣ m*p := by
        intro hs
        have he := orderOf_dvd_iff_pow_eq_one.mp hs
        rw [pow_mul] at he
        have ht := IsConj.pow p ((in_class _ _).mp h)
        rw [he] at ht
        obtain ⟨x,hx⟩ := isConj_iff.mp ht.symm
        exact hg (by simpa using hx.symm)
      exact support _ _ hd hw hn
  · rfl

theorem fibre_from_traces (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1) (p : ℕ) (hp : p.Prime) (hd : p ∣ orderOf u)
    (h : ∀ g : G, g^p = 1 →
      diagonalTrace g (orderOf u / p) (orderOf u) u.val =
        diagonalTrace g 1 p (u.val ^ (orderOf u / p)) ∧
      (diagonalTrace g 1 p (u.val ^ (orderOf u / p)) = 0 ∨
        diagonalTrace g 1 p (u.val ^ (orderOf u / p)) = centralSize g)) :
    (∀ g : G, fibre g (orderOf u / p) u.val = epsilon g (u.val ^ (orderOf u / p))) ∧
    ∃ a : G, orderOf a = p ∧ selected (u.val ^ (orderOf u / p)) a := by
  let m := orderOf u / p
  have hm : m*p = orderOf u := Nat.div_mul_cancel hd
  have hw : u.val ^ orderOf u = 1 := by
    rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; rfl
  have hv : (u.val^m)^p = 1 := by rw [← pow_mul, hm, hw]
  have he (g : G) : fibre g m u.val = epsilon g (u.val^m) ∧
      (epsilon g (u.val^m) = 0 ∨ epsilon g (u.val^m) = 1) := by
    by_cases hg : g^p = 1
    · obtain ⟨h₁,h₂⟩ := h g hg
      have ht : diagonalTrace g 1 p (u.val^m) = (centralSize g : ℤ) * epsilon g (u.val^m) := by
        rw [diagonal_fibre _ _ hp.pos _ hv]
        simp [fibre,epsilon]
      rw [diagonal_fibre g _ hu _ hw, ht] at h₁
      rw [ht] at h₂
      have hn := Int.natCast_ne_zero.mpr (centralSize_pos g).ne'
      exact ⟨mul_left_cancel₀ hn h₁, h₂.imp (fun e => (mul_eq_zero.mp e).resolve_left hn)
        (fun e => mul_left_cancel₀ hn (e.trans (mul_one _).symm))⟩
    · have e := support g _ hp.pos hv (mt orderOf_dvd_iff_pow_eq_one.mp hg)
      rw [e, unsupported_fibre g m p _ (hm.symm ▸ hu) (by rw [hm,hw]) hg]
      exact ⟨rfl,Or.inl rfl⟩
  refine ⟨fun g => (he g).1, ?_⟩
  obtain ⟨a,hs⟩ := select_class (fun g => (he g).2) (by rw [aug_pow,ha,one_pow])
  refine ⟨a,?_,hs⟩
  have h1 := hs a
  rw [ite_eq_left ((in_class _ _).mpr (IsConj.refl _))] at h1
  have had : orderOf a ∣ p := by
    by_contra hn
    exact zero_ne_one ((support a _ hp.pos hv hn).symm.trans h1)
  apply ((Nat.dvd_prime hp).mp had).resolve_left
  intro h0
  have horder : orderOf (u^m) = p := orderOf_pow_orderOf_div hu.ne' hd
  have hzero := berman_higman (u^m) (by rw [horder]; exact hp.one_lt)
    (by rw [Units.val_pow_eq_pow_val,aug_pow,ha,one_pow])
  rw [Units.val_pow_eq_pow_val] at hzero
  have eq : classSet (1 : G) = {1} := by
    ext x
    simp [in_class, isConj_iff, eq_comm]
  rw [orderOf_eq_one_iff.mp h0] at h1
  simp [epsilon,eq,hzero] at h1

end PrimeOrder
