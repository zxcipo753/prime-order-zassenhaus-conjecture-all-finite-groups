module
public import PrimeOrder.Support
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section

open Function Finset MonoidAlgebra
namespace PrimeOrder

section
variable {ι A : Type*} {n : ℕ}

def turn (w : Fin (n+1) → ι) : Fin (n+1) → ι := Fin.snoc (fun i => w i.succ) (w 0)

theorem read_turn (w : Fin (n+1) → ι) (i : Fin (n+1)) : turn^[i.val] w 0 = w i := by
  induction i using Fin.induction generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply, ← Fin.val_castSucc i, ih]
    exact Fin.snoc_castSucc _ _ _

theorem turn_period (w : Fin (n+1) → ι) : IsPeriodicPt turn (n+1) w := by
  have lap (v : Fin (n+1) → ι) : turn^[n+1] v 0 = v 0 := by
    rw [iterate_succ_apply]
    exact (read_turn (turn v) (Fin.last n)).trans (Fin.snoc_last _ _)
  change turn^[n+1] w = w
  ext i
  rw [← read_turn (turn^[n+1] w) i, ← iterate_add_apply, Nat.add_comm i.val, iterate_add_apply, lap, read_turn]

theorem turn_fixed (w : Fin (n+1) → ι) : turn w = w ↔ ∃ a : ι, (fun _ => a) = w := by
  constructor
  · intro h
    exact ⟨w 0, funext fun i => by rw [← read_turn w i, iterate_fixed h]⟩
  · rintro ⟨a,rfl⟩
    ext i
    cases i using Fin.lastCases <;> simp [turn]

theorem cyclic_power [Fintype ι] [Ring A] (a : ι → A) (t : A →+ ℤ)
    (ht : ∀ x y, t (x*y) = t (y*x)) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ t ((∑ i, a i)^p) - ∑ i, t ((a i)^p) := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let f (w : Fin (r+1) → ι) := t (List.ofFn fun i => a (w i)).prod
  have hi : Injective (turn (n := r) (ι := ι)) := by
    intro w v h
    exact (turn_period w).eq.symm.trans
      ((congrArg (fun y => turn^[r] y) h).trans (turn_period v).eq)
  have hf (w : Fin (r+1) → ι) : f (turn w) = f w := by
    unfold f
    rw [List.ofFn_succ' (fun i => a (turn w i)), List.ofFn_succ (f := fun i => a (w i)),
      List.prod_cons, ht (a (w 0))]
    simp [turn, List.concat_eq_append]
  have hd : (↑(r+1 : ℕ) : ℤ) ∣ ∑ w : Fin (r+1) → ι, if turn w = w then 0 else f w := by
    apply orbit_sum_dvd turn hi
    · intro w
      simp only [hi.eq_iff, hf]
    · intro w hw
      rcases (Nat.dvd_prime hp).mp (turn_period w).minimalPeriod_dvd with e|e
      · have h : turn w = w := minimalPeriod_eq_one_iff_isFixedPt.mp e
        exact (hw (ite_eq_left h)).elim
      · exact dvd_of_eq e.symm
  have eq : (∑ w : Fin (r+1) → ι, if turn w = w then f w else 0) = ∑ i, t ((a i)^(r+1)) := by
    rw [← sum_filter]
    have hs : univ.filter (fun w : Fin (r+1) → ι => turn w = w) =
        univ.image (fun i : ι => fun _ : Fin (r+1) => i) := by
      ext w
      simp [turn_fixed]
    rw [hs, sum_image (fun _ _ _ _ h => congrFun h 0)]
    simp [f, List.ofFn_const, pow_succ']
  rw [expand_words, map_sum, ← eq, ← sum_sub_distrib]
  convert hd using 1
  apply sum_congr rfl
  intro w _
  split <;> simp [f]

end

variable {G : Type*} [Group G] [Fintype G]

theorem epsilon_mul (s : G) (x y : MonoidAlgebra ℤ G) :
    epsilon s (x*y) = epsilon s (y*x) := by
  have e : action s (x*y) = LinearMap.mulRight ℤ y * action s x := by
    apply LinearMap.ext
    intro v
    simp [action, mul_assoc]
  have e' : action s (y*x) = action s x * LinearMap.mulRight ℤ y := by
    apply LinearMap.ext
    intro v
    simp [action, mul_assoc]
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (centralSize_pos s).ne')
  rw [← trace_action, ← trace_action, e, e', LinearMap.trace_mul_comm]

open scoped Classical

theorem epsilon_single (s g : G) (c : ℤ) :
    epsilon s (single g c) = if g ∈ classSet s then c else 0 := by
  classical
  simp [epsilon, Finsupp.single_apply]

def fibre (s : G) (k : ℕ) (w : MonoidAlgebra ℤ G) : ℤ :=
  ∑ g : G, if g^k ∈ classSet s then w.coeff g else 0

theorem power_congruence (s : G) (w : MonoidAlgebra ℤ G) {r : ℕ} (hr : r.Prime) :
    ((epsilon s (w^r) : ℤ) : ZMod r) = (fibre s r w : ZMod r) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let t : MonoidAlgebra ℤ G →+ ℤ :=
    { toFun := epsilon s
      map_zero' := by simp [epsilon]
      map_add' := by simp [epsilon, sum_add_distrib] }
  have h := cyclic_power (fun g => single g (w.coeff g)) t (epsilon_mul s) hr
  have hw : (∑ g, single g (w.coeff g)) = w := by
    rw [← Finsupp.sum_fintype w.coeff single (by simp)]
    exact sum_coeff_single _
  rw [hw] at h
  have eq := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ r).mpr h
  refine eq.symm.trans ?_
  rw [fibre, Int.cast_sum, Int.cast_sum]
  apply sum_congr rfl
  intro g _
  change ((epsilon s (single g (w.coeff g) ^ r) : ℤ) : ZMod r) = _
  rw [single_pow, epsilon_single]
  split <;> simp [ZMod.pow_card]

end PrimeOrder
