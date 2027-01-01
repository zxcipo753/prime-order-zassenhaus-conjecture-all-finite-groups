module
public import PrimeOrder.Transfer
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section

open Finset MonoidAlgebra

namespace PrimeOrder

section
variable {A : Type*} [Ring A]

def conjugation (u : Aˣ) : A →+* A where
  toFun x := ↑u * x * ↑u⁻¹
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]
  map_one' := by simp
  map_mul' _ _ := by simp [mul_assoc]

theorem conjugation_power (u : Aˣ) (i : ℕ) (x : A) :
    (conjugation u ^ i) x = ↑(u^i) * x * ↑(u^i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [step_left, h, pow_succ']
    change (↑u : A) * _ * (↑u⁻¹ : A) = _
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

end

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem trace_from_transfer (u : (Module.End R V)ˣ) {m p : ℕ} (hm : 0 < m)
    (hp : 0 < p) (hu : u ^ (m*p) = 1)
    (D : Module.End R V) (hd : transfer (conjugation u ^ m) p D = 1)
    (sep : ∀ z : R, (∀ k : ℕ, (p : R)^k ∣ z) → z = 0) :
    LinearMap.trace R V (u : Module.End R V) = 0 := by
  let t : Module.End R V →+ R :=
    { toFun := fun x => LinearMap.trace R V (↑u * x)
      map_zero' := by simp
      map_add' := by simp [mul_add] }
  have ht (x y : Module.End R V) : t (x * y) = t (y * conjugation u x) := by
    change LinearMap.trace R V (↑u * (x*y)) =
      LinearMap.trace R V (↑u * (y * (↑u * x * ↑u⁻¹)))
    rw [LinearMap.trace_mul_comm R (↑u : Module.End R V) (y * _)]
    simp only [mul_assoc, Units.inv_mul, mul_one]
    rw [← mul_assoc, LinearMap.trace_mul_comm R _ y]
  have hσ : conjugation u ^ (m*p) = 1 := by
    ext x
    simp [conjugation_power, hu]
  have h := cyclic_vanishing _ hm hp hσ D hd t ht sep
  change LinearMap.trace R V (↑u * 1) = 0 at h
  rwa [mul_one] at h

variable {G : Type*} [Group G] [Fintype G]

def classSet (s : G) : Finset G := by
  classical
  exact univ.filter fun x => IsConj s x

theorem in_class (s x : G) : x ∈ classSet s ↔ IsConj s x := by
  classical
  simp [classSet]

def epsilon (s : G) (w : MonoidAlgebra R G) : R :=
  ∑ x ∈ classSet s, w.coeff x

def aug (w : MonoidAlgebra R G) : R := ∑ x, w.coeff x

def action (s : G) (w : MonoidAlgebra R G) : Module.End R (MonoidAlgebra R G) :=
  LinearMap.mulLeftRight R (of R G s⁻¹, w)

omit [Fintype G] in
theorem action_pow (s : G) (w : MonoidAlgebra R G) (k : ℕ) (y : MonoidAlgebra R G) :
    (action s w ^ k) y = of R G (s ^ k)⁻¹ * y * w ^ k := by
  induction k with
  | zero => simp only [pow_zero, inv_one, map_one, one_mul, mul_one, Module.End.one_apply]
  | succ k h =>
    rw [pow_succ' (action s w), Module.End.mul_apply, h]
    simp only [action, LinearMap.mulLeftRight_apply, pow_succ, mul_inv_rev, map_mul, mul_assoc]

def centralSize (s : G) : ℕ := by
  classical
  exact (univ.filter fun h : G => h⁻¹ * s * h = s).card

theorem centralSize_pos (s : G) : 0 < centralSize s := by
  classical
  exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩

theorem trace_action (s : G) (w : MonoidAlgebra R G) :
    LinearMap.trace R _ (action s w) = (centralSize s : R) * epsilon s w := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (basis G R), Matrix.trace]
  simp only [Matrix.diag_apply]
  have hd (i : G) : (LinearMap.toMatrix (basis G R) (basis G R) (action s w)) i i =
      w.coeff (i⁻¹ * s * i) := by
    rw [LinearMap.toMatrix_apply]
    change (of R G s⁻¹ * single i 1 * w).coeff i = _
    simp [of_apply, mul_assoc]
  simp_rw [hd]
  have maps : ∀ i ∈ (univ : Finset G), i⁻¹ * s * i ∈ classSet s := by
    intro i _
    exact (in_class _ _).mpr (isConj_iff.mpr ⟨i⁻¹, by simp⟩)
  rw [← sum_fiberwise_of_maps_to' maps w.coeff, epsilon, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_const, nsmul_eq_mul]
  congr 2
  obtain ⟨a, rfl⟩ := isConj_iff.mp ((in_class _ _).mp hx)
  apply card_equiv (Equiv.mulRight a)
  intro i
  simp only [mem_filter, mem_univ, true_and, show Equiv.mulRight a i = i*a from rfl]
  constructor
  · intro h
    calc
      _ = a⁻¹ * (i⁻¹ * s * i) * a := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = a * ((i*a)⁻¹ * s * (i*a)) * a⁻¹ := by group
      _ = _ := by rw [h]

def representative (z h : G) : G := ((↑(h⁻¹) : G ⧸ Subgroup.zpowers z).out)⁻¹

omit [Fintype G] in
theorem rep_shift (z h : G) (i : ℕ) : representative z (z^i*h) = representative z h := by
  unfold representative
  rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem h⁻¹
    ((Subgroup.zpowers z).inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) i))]

theorem rep_reached (z h : G) : ∃ i < orderOf z, z^i*h = representative z h := by
  classical
  have eq : ((↑(h⁻¹) : G ⧸ Subgroup.zpowers z).out : G ⧸ Subgroup.zpowers z) =
      (↑(h⁻¹) : G ⧸ Subgroup.zpowers z) := Quotient.out_eq' _
  obtain ⟨i,hi,he⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (QuotientGroup.eq.mp eq))
  exact ⟨i,mem_range.mp hi, by rw [he, mul_assoc, inv_mul_cancel, mul_one]; rfl⟩

theorem regular_transfer (s : G) (w : MonoidAlgebra R G) {m : ℕ} (hw : w^m = 1)
    (u : (Module.End R (MonoidAlgebra R G))ˣ) (hu : ↑u = action s w) :
    ∃ D, transfer (conjugation u ^ m) (orderOf (s^m)) D = 1 := by
  classical
  let z := s^m
  let b := basis G R
  let D := b.constr R fun h => if h = representative z h then b h else 0
  have shift (h : G) (i : ℕ) : (↑(u^(m*i)) : Module.End R _) (b (z^i*h)) = b h := by
    rw [Units.val_pow_eq_pow_val, hu, action_pow, pow_mul, pow_mul w, hw]
    change of R G (z^i)⁻¹ * of R G (z^i*h) * 1^i = of R G h
    rw [← map_mul, inv_mul_cancel_left, one_pow, mul_one]
  have term (h : G) (i : ℕ) : (((conjugation u ^ m) ^ i) D) (b h) =
      if z^i*h = representative z h then b h else 0 := by
    rw [← pow_mul, conjugation_power, Module.End.mul_apply, Module.End.mul_apply]
    have eq : (↑(u^(m*i))⁻¹ : Module.End R _) (b h) = b (z^i*h) := by
      rw [← shift h i, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
    rw [eq, show D (b (z^i*h)) = _ from b.constr_basis R _ _, rep_shift]
    split
    · exact shift _ _
    · exact map_zero _
  refine ⟨D, b.ext fun h => ?_⟩
  obtain ⟨i,hi,he⟩ := rep_reached z h
  rw [PrimeOrder.transfer, LinearMap.sum_apply]
  simp_rw [term]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi), ite_eq_left he, Module.End.one_apply]
  intro j hj hjne
  exact ite_eq_right fun h' => hjne (pow_injOn_Iio_orderOf (mem_range.mp hj) hi
    (mul_right_cancel (h'.trans he.symm)))

theorem support (s : G) (w : MonoidAlgebra ℤ G) {d : ℕ} (hd : 0 < d) (hw : w^d = 1)
    (hs : ¬ orderOf s ∣ d) : epsilon s w = 0 := by
  let p := orderOf (s^d)
  have hp : 1 < p := lt_of_le_of_ne (orderOf_pos _) (Ne.symm fun h =>
    hs (orderOf_dvd_iff_pow_eq_one.mpr (orderOf_eq_one_iff.mp h)))
  have ha : (action s w) ^ (d*p) = 1 := by
    apply LinearMap.ext
    intro x
    rw [action_pow, pow_mul, pow_mul w, hw, show (s^d)^p = 1 from pow_orderOf_eq_one _]
    rw [inv_one, map_one, one_mul, one_pow, mul_one, Module.End.one_apply]
  obtain ⟨u,hu⟩ := IsUnit.of_pow_eq_one ha (Nat.mul_pos hd (by omega)).ne'
  obtain ⟨D,hD⟩ := regular_transfer s w hw u hu
  have hn : u ^ (d*p) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, ha]; rfl)
  have h := trace_from_transfer u hd (show 0 < p by omega) hn D hD (by
    intro x hx
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hx x.natAbs)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.lt_pow_self hp)
  rw [hu, trace_action] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr (centralSize_pos s).ne')

end PrimeOrder
