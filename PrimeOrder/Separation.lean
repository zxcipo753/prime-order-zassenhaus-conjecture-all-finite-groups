module
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic

@[expose] public section
noncomputable section

open MonoidAlgebra Representation LinearMap

namespace PrimeOrder

variable {U E R : Type*} [CommGroup U] [Fintype U] [Group E] [CommRing R]

def normLine (R U : Type*) [CommRing R] [CommGroup U] [Fintype U] :
    R →ₗ[R] MonoidAlgebra R U :=
  LinearMap.toSpanSingleton R _ (∑ g : U, single g 1)

theorem normLine_coeff (x : R) (g : U) : (normLine R U x).coeff g = x := by
  classical
  simp [normLine, coeff_sum, Finsupp.single_apply]

theorem normLine_fixed (x : R) (g : U) : leftRegular R U g (normLine R U x) = normLine R U x := by
  simp only [normLine,toSpanSingleton_apply,map_smul,map_sum,leftRegular,ofMulAction_single]
  exact congrArg (x • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h : U => single h (1 : R)))

def regularAug (R U : Type*) [CommRing R] [CommGroup U] :
    MonoidAlgebra R U →ₗ[R] R :=
  (Finsupp.linearCombination R (fun _ => (1 : R))).comp (coeffLinearEquiv R).toLinearMap

omit [Fintype U] in
theorem regularAug_single (x : R) (g : U) : regularAug R U (single g x) = x := by
  change Finsupp.linearCombination R (fun _ => (1 : R)) (Finsupp.single g x) = x
  rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one]

omit [Fintype U] in
theorem regularAug_fixed (x : MonoidAlgebra R U) (g : U) :
    regularAug R U (leftRegular R U g x) = regularAug R U x := by
  induction x using MonoidAlgebra.induction_on with
  | of a => simp only [of_apply,leftRegular,ofMulAction_single,regularAug_single]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul r x h => rw [map_smul,map_smul,map_smul,h]

theorem periodic_exact (v : U) (hv : ∀ x, x ∈ Subgroup.zpowers v) :
    Function.Injective (normLine R U) ∧
    (normLine R U).range = ker (leftRegular R U v - LinearMap.id) ∧
    range (leftRegular R U v - LinearMap.id) = ker (regularAug R U) ∧
    Function.Surjective (regularAug R U) := by
  refine ⟨?_,?_,?_,fun x => ⟨single 1 x,regularAug_single _ _⟩⟩
  · intro x y h
    rw [← normLine_coeff x v, h, normLine_coeff]
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [mem_ker,sub_apply,id_apply,normLine_fixed,sub_self]
    · intro x hx
      rw [mem_ker,sub_apply,id_apply,sub_eq_zero] at hx
      refine ⟨x.coeff v,?_⟩
      ext g
      rw [normLine_coeff, coeff_of_leftRegular_of_generator v hv x hx g]
  · rw [← FiniteCyclicGroup.coinvariantsKer_eq_range _ v hv,
      FiniteCyclicGroup.coinvariantsKer_leftRegular_eq_ker]
    rfl

theorem split_separation (R : Type*) [CommRing R] (v : U) (hv : ∀ x, x ∈ Subgroup.zpowers v)
    (ι : U →* E) (J : Subgroup E) (r : E →* U) (hr : ∀ g, r (ι g) = g)
    (hj : ∀ j ∈ J, r j = 1) :
    ∃ (ρ : Representation R E (MonoidAlgebra R U))
      (i : R →ₗ[R] MonoidAlgebra R U) (d : Module.End R (MonoidAlgebra R U))
      (a : MonoidAlgebra R U →ₗ[R] R) (s : R →ₗ[R] MonoidAlgebra R U),
      (∀ g, ρ (ι g) = leftRegular R U g) ∧
      Function.Injective i ∧ i.range = d.ker ∧ d.range = a.ker ∧ Function.Surjective a ∧
      (∀ g x, ρ g (i x) = i x) ∧ (∀ g, Commute d (ρ g)) ∧ (∀ g x, a (ρ g x) = a x) ∧
      (∀ x, a (s x) = x) ∧ ∀ j ∈ J, ∀ x, ρ j (s x) = s x := by
  obtain ⟨hi,h₁,h₂,ha⟩ := periodic_exact (R := R) v hv
  refine ⟨(leftRegular R U).comp r, normLine R U, leftRegular R U v - LinearMap.id,
    regularAug R U, lsingle 1,fun g => ?_,hi,h₁,h₂,ha,
    fun g x => normLine_fixed x (r g),fun g => ?_,fun g x => regularAug_fixed x (r g),
    fun x => regularAug_single x 1,fun j h x => ?_⟩
  · rw [MonoidHom.comp_apply,hr]
  · change (leftRegular R U v - 1) * leftRegular R U (r g) =
      leftRegular R U (r g) * (leftRegular R U v - 1)
    rw [sub_mul,mul_sub,one_mul,mul_one,← map_mul,← map_mul,mul_comm v]
  · rw [MonoidHom.comp_apply,hj j h,map_one,Module.End.one_apply]

end PrimeOrder
