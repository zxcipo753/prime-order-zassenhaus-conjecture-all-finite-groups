module
public import PrimeOrder.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MonoidAlgebra Module.End
namespace PrimeOrder

theorem sum_real_bound (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
    s.sum.re ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := (Complex.re_le_norm z).trans_eq (h z (by simp))
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_comm z.re]
    exact add_le_add hs hz

theorem trace_rigidity {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (F : Module.End ℂ V) {d : ℕ} (hd : d ≠ 0) (hF : F^d = 1)
    (ht : (Module.finrank ℂ V : ℝ) ≤ (LinearMap.trace ℂ V F).re) : F = 1 := by
  have hs := IsAlgClosed.splits F.charpoly
  have hem (z : ℂ) : z ∈ F.charpoly.roots ↔ F.HasEigenvalue z :=
    (Polynomial.mem_roots F.charpoly_monic.ne_zero).trans (hasEigenvalue_iff_isRoot_charpoly F z).symm
  have hn (z : ℂ) (hz : z ∈ F.charpoly.roots) : ‖z‖ = 1 := by
    obtain ⟨x,hx⟩ := ((hem z).mp hz).exists_hasEigenvector
    have he := hx.pow_apply d
    rw [hF, Module.End.one_apply] at he
    exact Complex.norm_eq_one_of_pow_eq_one
      (smul_left_injective ℂ hx.2 (he.symm.trans (one_smul ℂ x).symm)) hd
  rw [trace_eq_sum_roots_charpoly_of_splits hs, ← F.charpoly_natDegree,
    hs.natDegree_eq_card_roots] at ht
  have hall (z : ℂ) (hz : F.HasEigenvalue z) : z = 1 := by
    have hz' := hn z ((hem z).mpr hz)
    obtain ⟨s,he⟩ := Multiset.exists_cons_of_mem ((hem z).mpr hz)
    have hr := sum_real_bound s (fun w hw => hn w (he.symm ▸ Multiset.mem_cons_of_mem hw))
    rw [he, Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one] at ht
    have hle := Complex.re_le_norm z
    have h1 : z.re = 1 := by linarith
    exact Complex.ext h1 (Complex.abs_re_eq_norm.mp (by rw [h1, abs_one, hz']))
  have sem : F.IsSemisimple := isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hd) one_ne_zero).squarefree
    (by simp [hF])
  have all : (⊤ : Submodule ℂ V) ≤ F.eigenspace 1 := by
    rw [← sem.iSup_eigenspace_eq_top]
    apply iSup_le
    intro z
    by_cases h : F.eigenspace z = ⊥
    · rw [h]; exact bot_le
    · rw [hall z (hasEigenvalue_iff.mpr h)]
  apply LinearMap.ext
  intro v
  simpa only [one_smul, Module.End.one_apply] using
    (mem_eigenspace_iff.mp (all (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)))

variable {G : Type*} [Group G] [Fintype G]

theorem trace_identity {R : Type*} [CommRing R] (w : MonoidAlgebra R G) :
    LinearMap.trace R _ (action 1 w) = (Fintype.card G : R) * w.coeff 1 := by
  classical
  have h : classSet (1 : G) = {1} := by
    ext x
    simp [in_class, isConj_iff, eq_comm]
  rw [trace_action]
  simp [centralSize, epsilon, h]

theorem positive_identity (w : MonoidAlgebra ℤ G) {d : ℕ} (hd : 0 < d)
    (hw : w ^ d = 1) (hc : 1 ≤ w.coeff 1) : w = 1 := by
  let W := mapRingHom G (Int.castRingHom ℂ) w
  have hW : W ^ d = 1 := by unfold W; rw [← map_pow, hw, map_one]
  have hF : (action 1 W)^d = 1 := by
    apply LinearMap.ext
    intro x
    rw [action_pow, one_pow, inv_one, map_one, one_mul, hW, mul_one, Module.End.one_apply]
  have ht : (Module.finrank ℂ (MonoidAlgebra ℂ G) : ℝ) ≤
      (LinearMap.trace ℂ _ (action 1 W)).re := by
    rw [Module.finrank_eq_card_basis (basis G ℂ), trace_identity]
    unfold W
    rw [coeff_mapRingHom, Int.coe_castRingHom, Complex.mul_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.natCast_re, Complex.intCast_re]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hc)
  have he := DFunLike.congr_fun (trace_rigidity _ hd.ne' hF ht) (1 : MonoidAlgebra ℂ G)
  change of ℂ G 1⁻¹ * 1 * W = 1 at he
  rw [inv_one, map_one, mul_one, one_mul] at he
  have h : W = mapRingHom G (Int.castRingHom ℂ) 1 := he.trans (map_one _).symm
  ext x
  have e := congrArg (fun y : MonoidAlgebra ℂ G => y.coeff x) h
  change W.coeff x = _ at e
  unfold W at e
  rw [coeff_mapRingHom, coeff_mapRingHom] at e
  exact Int.cast_injective (α := ℂ) e

theorem aug_one {R : Type*} [CommRing R] : aug (1 : MonoidAlgebra R G) = 1 := by
  classical
  simp [aug, one_def, Finsupp.single_apply]

theorem berman_higman (w : (MonoidAlgebra ℤ G)ˣ) (hw : 1 < orderOf w)
    (ha : aug (w : MonoidAlgebra ℤ G) = 1) : (w : MonoidAlgebra ℤ G).coeff 1 = 0 := by
  have h : (w : MonoidAlgebra ℤ G) ^ orderOf w = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rcases lt_trichotomy 0 ((w : MonoidAlgebra ℤ G).coeff 1) with hc|hc|hc
  · have he := positive_identity _ (by omega) h (by omega)
    have hu : w = 1 := Units.ext he
    rw [hu, orderOf_one] at hw
    exact (lt_irrefl _ hw).elim
  · exact hc.symm
  · have hn : (-(w : MonoidAlgebra ℤ G)) ^ (2 * orderOf w) = 1 := by
      rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2, pow_mul, h, one_pow]
    have he := positive_identity _ (by omega) hn (by rw [coeff_neg, Finsupp.neg_apply]; omega)
    have ht := congrArg aug he
    rw [aug_one, show aug (-(w : MonoidAlgebra ℤ G)) = -aug (w : MonoidAlgebra ℤ G) by
      simp [aug], ha] at ht
    omega

theorem corollary4 (w : (MonoidAlgebra ℤ G)ˣ) (hw : 0 < orderOf w) :
    (∀ s : G, ¬ orderOf s ∣ orderOf w → epsilon s (w : MonoidAlgebra ℤ G) = 0) ∧
    (aug (w : MonoidAlgebra ℤ G) = 1 → 1 < orderOf w →
      (w : MonoidAlgebra ℤ G).coeff 1 = 0) := by
  refine ⟨fun s hs => support s _ hw ?_ hs, fun ha hd => berman_higman w hd ha⟩
  rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
  rfl

end PrimeOrder
