module
public import PrimeOrder.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

noncomputable section
open MonoidAlgebra
namespace PrimeOrder

variable {p : ℕ} [hp : Fact p.Prime]

theorem padic_separated (z : ℤ_[p]) (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ z) :
    z = 0 := by
  by_contra hn
  have hl := (PadicInt.mem_span_pow_iff_le_valuation z hn (z.valuation+1)).mp
    (Ideal.mem_span_singleton.mpr (h _))
  omega

theorem unit_perturbation {W : Type*} [AddCommGroup W] [Module ℤ_[p] W]
    [Module.Finite ℤ_[p] W] (B : Module.End ℤ_[p] W) : IsUnit (1 - p • B) := by
  rw [Module.End.isUnit_iff]
  apply OrzechProperty.bijective_of_surjective_endomorphism
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal ℤ_[p])
    Module.Finite.fg_top (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
  intro x _
  refine Submodule.mem_sup.mpr ⟨_, LinearMap.mem_range_self _ x, (p : ℤ_[p]) • B x,
    Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal _).mpr PadicInt.p_nonunit)
      Submodule.mem_top, ?_⟩
  simp [Nat.cast_smul_eq_nsmul]

variable {U : Type*} [CommGroup U] [Fintype U]

theorem group_residue {b : ℕ} (hc : Fintype.card U = p^b)
    (I : Ideal (MonoidAlgebra ℤ_[p] U)) [I.IsMaximal] (g : U) :
    Ideal.Quotient.mk I (of ℤ_[p] U g) = 1 := by
  have fin : Module.Finite ℤ_[p] (MonoidAlgebra ℤ_[p] U) :=
    Module.Finite.of_basis (basis U ℤ_[p])
  have hi := IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := ℤ_[p]) I)
  have h : (p : MonoidAlgebra ℤ_[p] U) ∈ I := by
    rw [← map_natCast (algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] U)), ← Ideal.mem_under, hi]
    exact (IsLocalRing.mem_maximalIdeal _).mpr PadicInt.p_nonunit
  have : CharP (MonoidAlgebra ℤ_[p] U ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h)
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := p^b)
  rw [sub_pow_char_pow, one_pow, ← map_pow, ← map_pow, ← hc, pow_card_eq_one,
    map_one, map_one, sub_self]

theorem group_ring_local {b : ℕ} (hc : Fintype.card U = p^b) :
    IsLocalRing (MonoidAlgebra ℤ_[p] U) := by
  have fin : Module.Finite ℤ_[p] (MonoidAlgebra ℤ_[p] U) :=
    Module.Finite.of_basis (basis U ℤ_[p])
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (MonoidAlgebra ℤ_[p] U)
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨I,hI, fun J hJ => ?_⟩
  have reduce (x : MonoidAlgebra ℤ_[p] U) :
      ∃ r : ℤ_[p], ∀ K : Ideal (MonoidAlgebra ℤ_[p] U), K.IsMaximal →
        Ideal.Quotient.mk K x = Ideal.Quotient.mk K (algebraMap ℤ_[p] _ r) := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      exact ⟨1, fun K hK => by rw [group_residue hc K, map_one, map_one]⟩
    | add x y hx hy =>
      obtain ⟨r,hr⟩ := hx
      obtain ⟨s,hs⟩ := hy
      exact ⟨r+s, fun K hK => by rw [map_add, hr K hK, hs K hK, map_add, map_add]⟩
    | smul a x hx =>
      obtain ⟨r,hr⟩ := hx
      exact ⟨a*r, fun K hK => by rw [Algebra.smul_def, map_mul, hr K hK, map_mul, map_mul]⟩
  ext x
  obtain ⟨r,hr⟩ := reduce x
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem (I := I),
    hr J hJ, hr I hI, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.mem_under, ← Ideal.mem_under, IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := ℤ_[p]) J),
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := ℤ_[p]) I)]

end PrimeOrder
