module
public import PrimeOrder.Splitting
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section

namespace PrimeOrder
open LinearMap

theorem closure_idempotent {A : Type*} [Monoid A] [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [ContinuousMul A] (f : A) :
    ∃ e ∈ closure (Set.range (fun n : ℕ => f^(n+1))),
      e*e = e ∧ ∀ b : A, Commute f b → Commute e b := by
  let S : Subsemigroup A :=
    { carrier := Set.range fun n : ℕ => f^(n+1)
      mul_mem' := by
        rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
        exact ⟨m+1+n, by simp only [Nat.add_assoc (m+1) n 1, pow_add f (m+1) (n+1)]⟩ }
  have hn : (closure (S : Set A)).Nonempty := ⟨f,subset_closure ⟨0, pow_one _⟩⟩
  have hs (x : A) (hx : x ∈ closure (S : Set A)) (y : A)
      (hy : y ∈ closure (S : Set A)) : x*y ∈ closure (S : Set A) :=
    S.topologicalClosure.mul_mem hx hy
  obtain ⟨e,he,hi⟩ := exists_idempotent_in_compact_subsemigroup
    (fun a : A => continuous_id.mul continuous_const) _ hn isClosed_closure.isCompact hs
  refine ⟨e,he,hi, fun b hb => ?_⟩
  have ht : (S : Set A) ⊆ {x | x*b = b*x} := by
    rintro _ ⟨i,rfl⟩
    exact (hb.pow_left _).eq
  exact closure_minimal ht (isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)) he

variable {p : ℕ} [hp : Fact p.Prime]

theorem approximate_matrix {ι : Type*} [Fintype ι] {s : Set (Matrix ι ι ℤ_[p])}
    {e : Matrix ι ι ℤ_[p]} (he : e ∈ closure s) :
    ∃ X ∈ s, ∃ B : Matrix ι ι ℤ_[p], e - X = p • B := by
  let O (i j : ι) := {x : Matrix ι ι ℤ_[p] | ‖e i j - x i j‖ < 1}
  have ho (i j : ι) : IsOpen (O i j) :=
    isOpen_lt (Continuous.norm (Continuous.sub (continuous_const (y := e i j))
      (Continuous.matrix_elem continuous_id i j))) continuous_const
  obtain ⟨X,hX,hXs⟩ := mem_closure_iff.mp he _ (isOpen_iInter_of_finite
    (fun i => isOpen_iInter_of_finite (ho i))) (by simp [O])
  have hdiv (i j : ι) : (p : ℤ_[p]) ∣ e i j - X i j :=
    (PadicInt.norm_lt_one_iff_dvd _).mp (Set.mem_iInter.mp (Set.mem_iInter.mp hX i) j)
  choose B hB using hdiv
  refine ⟨X,hXs,Matrix.of B,?_⟩
  apply Matrix.ext
  intro i j
  change e i j - X i j = p • B i j
  rw [nsmul_eq_mul,hB]

variable {W : Type*} [AddCommGroup W] [Module ℤ_[p] W]
  [Module.Finite ℤ_[p] W] [Module.Free ℤ_[p] W]

theorem endomorphism_alternative {H : Type*} (ρ : H → Module.End ℤ_[p] W)
    (hind : ∀ e : Module.End ℤ_[p] W, e*e = e → (∀ h, Commute e (ρ h)) → e = 0 ∨ e = 1)
    (f : Module.End ℤ_[p] W) (hf : ∀ h, Commute f (ρ h)) :
    IsUnit f ∨ ∃ n : ℕ, ∃ B : Module.End ℤ_[p] W, f^(n+1) = p • B := by
  classical
  let E := toMatrixAlgEquiv (Module.Free.chooseBasis ℤ_[p] W)
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] W
  have : CompactSpace (Matrix ι ι ℤ_[p]) := inferInstanceAs (CompactSpace (ι → ι → ℤ_[p]))
  obtain ⟨e,he,hi,hc⟩ := closure_idempotent (E f)
  have h₁ : E.symm e * E.symm e = E.symm e := by rw [← map_mul,hi]
  have h₂ (h : H) : Commute (E.symm e) (ρ h) := by
    apply E.injective
    rw [map_mul,map_mul,E.apply_symm_apply]
    exact (hc _ ((hf h).map E)).eq
  obtain ⟨_,⟨n,rfl⟩,B,hB⟩ := approximate_matrix he
  change e - (E f)^(n+1) = p • B at hB
  have eq := congrArg E.symm hB
  rw [map_sub,← map_pow,E.symm_apply_apply,map_nsmul] at eq
  rcases hind _ h₁ h₂ with h|h
  · right
    refine ⟨n,-E.symm B,?_⟩
    rw [h,zero_sub] at eq
    rw [smul_neg, ← eq, neg_neg]
  · left
    rw [h] at eq
    have hu : IsUnit (f^(n+1)) := by rw [← sub_sub_cancel 1 (f^(n+1)), eq]; exact unit_perturbation _
    rw [Module.End.isUnit_iff] at hu ⊢
    apply OrzechProperty.bijective_of_surjective_endomorphism
    intro y
    obtain ⟨x,hx⟩ := hu.2 y
    rw [pow_succ',Module.End.mul_apply] at hx
    exact ⟨_,hx⟩

end PrimeOrder
