module
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Function Finset

namespace PrimeOrder

variable {R A : Type*} [CommRing R] [Ring A]

theorem orbit_sum_dvd {α : Type*} [Fintype α] (T : α → α) (hi : Injective T)
    (f : α → R) (hf : ∀ x, f (T x) = f x) (d : ℕ)
    (hd : ∀ x, f x ≠ 0 → d ∣ minimalPeriod T x) : (d : R) ∣ ∑ x, f x := by
  classical
  suffices ∀ s : Finset α, (∀ x ∈ s, T x ∈ s) → (d : R) ∣ ∑ x ∈ s, f x from
    this univ fun _ _ => mem_univ _
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have hp := minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts x)
    let o := (range (minimalPeriod T x)).image fun i => T^[i] x
    have ho (j : ℕ) : T^[j] x ∈ o := by
      exact mem_image.mpr ⟨j % minimalPeriod T x, mem_range.mpr (Nat.mod_lt _ hp),
        iterate_mod_minimalPeriod_eq⟩
    have sub : o ⊆ s := by
      intro z hz
      obtain ⟨i, hi₁, rfl⟩ := mem_image.mp hz
      clear hi₁ hz
      induction i with
      | zero => exact hx
      | succ i h => rw [iterate_succ_apply']; exact hs _ h
    rw [← sum_sdiff sub]
    apply dvd_add
    · apply ih _ ((ssubset_iff_of_subset sdiff_subset).mpr ⟨x,hx,fun h =>
        (mem_sdiff.mp h).2 (ho 0)⟩)
      intro z hz
      refine mem_sdiff.mpr ⟨hs _ (mem_sdiff.mp hz).1, fun h => (mem_sdiff.mp hz).2 ?_⟩
      obtain ⟨i, _, he⟩ := mem_image.mp h
      have hh := ho (i + (minimalPeriod T x - 1))
      convert hh using 1
      apply hi
      rw [← iterate_succ_apply' T (i + (minimalPeriod T x - 1)) x, Nat.succ_eq_add_one, Nat.add_assoc, Nat.sub_add_cancel hp,
        iterate_add_minimalPeriod_eq, he]
    · have hk (i : ℕ) : f (T^[i] x) = f x := by
        induction i with
        | zero => rfl
        | succ i h => rw [iterate_succ_apply', hf, h]
      unfold o
      rw [sum_image (by
        intro a ha b hb hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha)
          (mem_range.mp hb)).mp hab)]
      simp only [hk, sum_const, card_range, nsmul_eq_mul]
      by_cases h : f x = 0
      · simp [h]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (hd x h)) _

theorem expand_words {ι : Type*} [Fintype ι] (a : ι → A) (n : ℕ) :
    (∑ i, a i) ^ n = ∑ w : Fin n → ι, (List.ofFn fun i => a (w i)).prod := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ', h, sum_mul, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    simp [List.ofFn_succ]

variable {m n : ℕ}

def twist (w : Fin (n+1) → ZMod m) : Fin (n+1) → ZMod m :=
  Fin.snoc (fun i => w i.succ) (w 0 + 1)

theorem twist_injective : Injective (twist (n := n) (m := m)) := by
  intro x y h
  ext i
  cases i using Fin.cases with
  | zero => simpa [twist] using congrFun h (Fin.last n)
  | succ i => simpa [twist] using congrFun h i.castSucc

theorem twist_lap (w : Fin (n+1) → ZMod m) :
    twist^[n+1] w 0 = w 0 + 1 := by
  have aux (j : ℕ) (hj : j ≤ n) (v : Fin (n+1) → ZMod m) :
      twist^[j] v 0 = v ⟨j, by omega⟩ := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply, ih (by omega) (twist v)]
      exact Fin.snoc_castSucc _ _ (⟨j, by omega⟩ : Fin n)
  rw [iterate_succ_apply, aux n le_rfl]
  exact Fin.snoc_last _ _

theorem twist_period {p k : ℕ} (hm : p ∣ m) (hn : n + 1 = p ^ k)
    (w : Fin (n+1) → ZMod m) : p ^ (k+1) ∣ minimalPeriod twist w := by
  have step (b : ℕ) (h : minimalPeriod twist w ∣ (n+1)*b) : p ∣ b := by
    have e : twist^[(n+1)*b] w = w := isPeriodicPt_iff_minimalPeriod_dvd.mpr h
    have lap (r : ℕ) : twist^[(n+1)*r] w 0 = w 0 + (r : ZMod m) := by
      induction r with
      | zero => simp
      | succ r hr =>
        rw [Nat.mul_succ, Nat.add_comm ((n+1)*r), iterate_add_apply, twist_lap, hr,
          Nat.cast_succ, add_assoc]
    have z := lap b
    rw [e] at z
    exact hm.trans ((ZMod.natCast_eq_zero_iff b m).mp (by simpa using z.symm))
  suffices ∀ j ≤ k+1, p^j ∣ minimalPeriod twist w from this _ le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    have gd := step b (by
      rw [hb]
      exact mul_dvd_mul_right (show p ^ j ∣ n+1 by rw [hn]; exact pow_dvd_pow p (by omega)) b)
    rw [hb, pow_succ]
    exact Nat.mul_dvd_mul_left _ gd

theorem twisted_power_dvd [NeZero m] {p : ℕ} (hp : 0 < p) (hm : p ∣ m)
    (a : ZMod m → A) (t : A →+ R) (ht : ∀ i y, t (a i * y) = t (y * a (i+1)))
    (k : ℕ) : (p : R) ^ (k+1) ∣ t ((∑ i, a i) ^ (p^k)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne')
  rw [hn, expand_words, map_sum, ← Nat.cast_pow]
  apply orbit_sum_dvd twist twist_injective _ _ _ (fun x _ => twist_period hm hn.symm x)
  intro w
  rw [List.ofFn_succ' (fun i => a (twist w i)), List.ofFn_succ (f := fun i => a (w i)),
    List.prod_cons, ht]
  simp [twist, List.concat_eq_append]

end PrimeOrder
