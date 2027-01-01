module
public import PrimeOrder.Congruence

@[expose] public section
noncomputable section
open Finset MonoidAlgebra
open scoped Classical

namespace PrimeOrder

variable {G : Type*} [Group G] [Fintype G]

local instance classes : Fintype (ConjClasses G) :=
  Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective

def rep (C : ConjClasses G) : G := Classical.choose (ConjClasses.mk_surjective C)

omit [Fintype G] in
theorem rep_spec (C : ConjClasses G) : ConjClasses.mk (rep C) = C :=
  Classical.choose_spec (ConjClasses.mk_surjective C)

def mass (w : MonoidAlgebra ℤ G) (C : ConjClasses G) : ℤ := epsilon (rep C) w

theorem in_rep (C : ConjClasses G) (x : G) :
    x ∈ classSet (rep C) ↔ ConjClasses.mk x = C := by
  rw [in_class, ← ConjClasses.mk_eq_mk_iff_isConj, rep_spec, eq_comm]

theorem mass_mk (s : G) (w : MonoidAlgebra ℤ G) : mass w (ConjClasses.mk s) = epsilon s w := by
  have h : classSet (rep (ConjClasses.mk s)) = classSet s := by
    ext g
    rw [in_rep, in_class, ← ConjClasses.mk_eq_mk_iff_isConj, eq_comm]
  rw [mass, epsilon, epsilon, h]

theorem sum_mass (w : MonoidAlgebra ℤ G) :
    ∑ C : ConjClasses G, mass w C = aug w := by
  unfold aug
  rw [← sum_fiberwise univ (ConjClasses.mk : G → _)]
  apply sum_congr rfl
  intro C _
  have he : classSet (rep C) = univ.filter (fun g => ConjClasses.mk g = C) := by
    ext i
    simp [in_rep]
  rw [mass, epsilon, he]

theorem fibre_classes (s : G) (k : ℕ) (w : MonoidAlgebra ℤ G) :
    fibre s k w = ∑ C : ConjClasses G, if (rep C)^k ∈ classSet s then mass w C else 0 := by
  unfold fibre
  rw [← sum_fiberwise univ (ConjClasses.mk : G → _)]
  apply sum_congr rfl
  intro C _
  have he : classSet (rep C) = univ.filter (fun g => ConjClasses.mk g = C) := by
    ext i
    simp [in_rep]
  rw [mass, epsilon, ← he]
  have ht (x : G) (hx : x ∈ classSet (rep C)) :
      x^k ∈ classSet s ↔ (rep C)^k ∈ classSet s := by
    have ht := IsConj.pow k ((in_class _ _).mp hx)
    rw [in_class, in_class]
    exact ⟨fun h => h.trans ht.symm,fun h => h.trans ht⟩
  split
  · next h => exact sum_congr rfl fun x hx => ite_eq_left ((ht x hx).mpr h)
  · next h => exact sum_eq_zero fun x hx => ite_eq_right ((ht x hx).not.mpr h)

def selected (w : MonoidAlgebra ℤ G) (a : G) : Prop :=
  ∀ s : G, epsilon s w = if a ∈ classSet s then 1 else 0

theorem selected_fibre {w : MonoidAlgebra ℤ G} {a : G} (h : selected w a)
    (s : G) (k : ℕ) : fibre s k w = if a^k ∈ classSet s then 1 else 0 := by
  unfold selected at h
  rw [fibre_classes, sum_eq_single_of_mem (ConjClasses.mk a) (mem_univ _)]
  · have ht := IsConj.pow k ((in_class _ _).mp ((in_rep (ConjClasses.mk a) a).mpr rfl))
    have he : (rep (ConjClasses.mk a))^k ∈ classSet s ↔ a^k ∈ classSet s :=
      (in_class _ _).trans ((iff_of_eq (by
        rw [← ConjClasses.mk_eq_mk_iff_isConj, ← ConjClasses.mk_eq_mk_iff_isConj,
          ConjClasses.mk_eq_mk_iff_isConj.mpr ht])).trans (in_class _ _).symm)
    simp only [mass_mk, h, he, ite_eq_left ((in_class _ _).mpr (IsConj.refl a))]
  · intro C _ hn
    have he : a ∉ classSet (rep C) := (in_rep C a).not.mpr (Ne.symm hn)
    simp [mass, h, he]

theorem select_class {w : MonoidAlgebra ℤ G} (h : ∀ s, epsilon s w = 0 ∨ epsilon s w = 1)
    (ha : aug w = 1) : ∃ a, selected w a := by
  have ht := (sum_mass w).trans ha
  obtain ⟨C,hC⟩ : ∃ C, mass w C = 1 := by
    by_contra! h'
    have he : ∑ C, mass w C = 0 := sum_eq_zero fun c _ => (h (rep c)).resolve_right (h' c)
    omega
  have he := sum_erase_add univ (mass w) (mem_univ C)
  have h0 : ∑ c ∈ univ.erase C, mass w c = 0 := by omega
  have hn (c : ConjClasses G) : 0 ≤ mass w c := by
    unfold mass
    rcases h (rep c) with e|e <;> simp [e]
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h0
  refine ⟨rep C, fun s => ?_⟩
  rw [← mass_mk]
  have eq : rep C ∈ classSet s ↔ ConjClasses.mk s = C := by
    rw [in_class, ← ConjClasses.mk_eq_mk_iff_isConj, rep_spec]
  split
  · next h' => rw [eq.mp h', hC]
  · next h' => exact hz _ (mem_erase.mpr ⟨eq.not.mp h',mem_univ _⟩)

theorem prime_step (w : MonoidAlgebra ℤ G) (a : G) (h : selected w a) {r : ℕ}
    (hr : r.Prime) (hb : ∀ s, epsilon s (w^r) = 0 ∨ epsilon s (w^r) = 1) :
    selected (w^r) (a^r) := by
  have : Fact r.Prime := ⟨hr⟩
  intro s
  have he := power_congruence s w hr
  rw [selected_fibre h] at he
  rcases hb s with e|e <;> rw [e] at he ⊢ <;> split at he <;>
    simp_all only [↓reduceIte, Int.cast_one, Int.cast_zero,
      one_ne_zero, zero_ne_one]

theorem compatible_powers (w : MonoidAlgebra ℤ G) (a : G) (h : selected w a)
    (hb : ∀ k : ℕ, ∀ s, epsilon s (w^k) = 0 ∨ epsilon s (w^k) = 1)
    (j : ℕ) : selected (w^j) (a^j) := by
  suffices ∀ i : ℕ, selected (w^i) (a^i) → selected (w^(i*j)) (a^(i*j)) by
    simpa using this 1 (by simpa using h)
  induction j using Nat.recOnMul with
  | zero =>
    intro i _
    rw [mul_zero, pow_zero, pow_zero]
    exact fun s => epsilon_single s 1 1
  | one => simp
  | prime r hr =>
    intro i hi
    rw [pow_mul, pow_mul]
    exact prime_step _ _ hi hr (by rw [← pow_mul]; exact hb _)
  | mul r k ih ik =>
    intro i hi
    rw [← mul_assoc]
    exact ik _ (ih _ hi)

end PrimeOrder
