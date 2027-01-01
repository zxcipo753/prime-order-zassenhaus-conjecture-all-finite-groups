module
public import PrimeOrder.ProjectiveTrace
public import PrimeOrder.Cases

@[expose] public section
noncomputable section
open MonoidAlgebra LinearMap
namespace PrimeOrder

variable {T : Type*} [CommGroup T] [Fintype T] {p : ℕ} [Fact p.Prime]
  {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module (MonoidAlgebra ℤ_[p] T) V]
  [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] T) V]
  [Module.Finite ℤ_[p] V] [Module.Free ℤ_[p] V]
  [Module (MonoidAlgebra ℤ_[p] T) ℤ_[p]] [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] T) ℤ_[p]]
  {P : Type*} [AddCommGroup P] [Module (MonoidAlgebra ℤ_[p] T) P]
  [Module.Projective (MonoidAlgebra ℤ_[p] T) P]

theorem uniform_trace
    (ht : ∀ (g : T) (r : ℤ_[p]), of ℤ_[p] T g • r = r)
    (A : V →ₗ[MonoidAlgebra ℤ_[p] T] ℤ_[p]) (B : ℤ_[p] →ₗ[MonoidAlgebra ℤ_[p] T] V)
    (i : V →ₗ[MonoidAlgebra ℤ_[p] T] P) (j : P →ₗ[MonoidAlgebra ℤ_[p] T] V)
    (h : ∀ x, j (i x) = x - B (A x)) :
    (∀ g : T, p ∣ orderOf g → trace ℤ_[p] V (act ℤ_[p] T V g).val = 0) ∨
    (∀ g : T, p ∣ orderOf g → trace ℤ_[p] V (act ℤ_[p] T V g).val = 1) := by
  rcases rank_one_split A B i j h with hp|⟨hp,⟨e⟩⟩
  · exact Or.inl (projective_trace hp)
  right
  let f := e.restrictScalars ℤ_[p]
  let inclusion := f.symm.toLinearMap.comp (LinearMap.inr ℤ_[p] ℤ_[p] A.ker)
  let projection := (LinearMap.snd ℤ_[p] ℤ_[p] A.ker).comp f.toLinearMap
  have split : projection.comp inclusion = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (f (f.symm (0,x))).2 = x
    rw [f.apply_symm_apply]
  have : Module.Projective ℤ_[p] A.ker := Module.Projective.of_split inclusion projection split
  have : Module.Finite ℤ_[p] A.ker := Module.Finite.of_surjective projection
    (fun x => ⟨inclusion x,DFunLike.congr_fun split x⟩)
  have : Module.Free ℤ_[p] A.ker := Module.free_of_flat_of_isLocalRing
  intro g hg
  have he : f.conj (act ℤ_[p] T V g).val =
      (LinearMap.id : Module.End ℤ_[p] ℤ_[p]).prodMap (act ℤ_[p] T A.ker g).val := by
    apply LinearMap.ext
    rintro ⟨r,x⟩
    change e (of ℤ_[p] T g • e.symm (r,x)) = (r,of ℤ_[p] T g • x)
    rw [map_smul,e.apply_symm_apply,Prod.smul_mk,ht]
  rw [← trace_conj' _ f,he,trace_prodMap',projective_trace hp g hg,trace_id,
    Module.finrank_self,Nat.cast_one,add_zero]

end PrimeOrder
