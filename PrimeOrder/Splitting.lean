module
public import PrimeOrder.Projective

@[expose] public section
noncomputable section

open LinearMap
namespace PrimeOrder

variable {R S L P : Type*} [CommRing R] [Ring S] [Algebra R S]
  [Module S R] [IsScalarTower R S R] [AddCommGroup L] [Module S L] [Module R L]
  [IsScalarTower R S L] [AddCommGroup P] [Module S P]

omit [Module R L] [IsScalarTower R S L] in
theorem scalar_composite (A : L →ₗ[S] R) (B : R →ₗ[S] L) (x : R) :
    A (B x) = x * A (B 1) := by
  have h := (A.comp B).map_smul_of_tower x (1 : R)
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h
  exact h

omit [Algebra R S] [IsScalarTower R S R] [Module R L] [IsScalarTower R S L] in
theorem split_kernel (A : L →ₗ[S] R) (B : R →ₗ[S] L) (h : ∀ x, A (B x) = x) :
    Nonempty (L ≃ₗ[S] R × A.ker) := by
  let Q := (LinearMap.id - B.comp A).codRestrict A.ker (by
    intro x
    change A (x - B (A x)) = 0
    rw [map_sub,h,sub_self])
  refine ⟨{ A.prod Q with
    invFun := fun x => B x.1 + x.2.val
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro x
    change B (A x) + (x - B (A x)) = x
    abel
  · rintro ⟨r,y⟩
    have hy : A (B r + y.val) = r := by rw [map_add,h,show A y.val = 0 from y.property,add_zero]
    apply Prod.ext hy
    apply Subtype.ext
    change B r + y.val - B (A (B r + y.val)) = y.val
    rw [hy,add_sub_cancel_left]

theorem rank_one_split [IsLocalRing R] [Module.Projective S P]
    (A : L →ₗ[S] R) (B : R →ₗ[S] L) (i : L →ₗ[S] P) (j : P →ₗ[S] L)
    (h : ∀ x, j (i x) = x - B (A x)) :
    Module.Projective S L ∨
      (Module.Projective S A.ker ∧ Nonempty (L ≃ₗ[S] R × A.ker)) := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (A (B 1)) with hu|hu
  · right
    obtain ⟨u,hu⟩ := hu
    let D : R →ₗ[S] L := (↑u⁻¹ : R) • B
    have hd (r : R) : A (D r) = r := by
      unfold D
      rw [LinearMap.smul_apply, A.map_smul_of_tower, scalar_composite, smul_eq_mul,
        ← hu, mul_comm r, ← mul_assoc, Units.inv_mul, one_mul]
    let Q := (LinearMap.id - D.comp A).codRestrict A.ker (by
      intro x
      change A (x - D (A x)) = 0
      rw [map_sub,hd,sub_self])
    refine ⟨Module.Projective.of_split (i.comp A.ker.subtype) (Q.comp j) ?_,split_kernel A D hd⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change j (i x.val) - D (A (j (i x.val))) = x.val
    rw [h,show A x.val = 0 from x.property,map_zero,sub_zero,show A x.val = 0 from x.property,
      map_zero,sub_zero]
  · left
    obtain ⟨u,hu⟩ := hu
    let D : L →ₗ[S] L := LinearMap.id + (↑u⁻¹ : R) • (B.comp A)
    apply Module.Projective.of_split i (D.comp j)
    apply LinearMap.ext
    intro x
    change j (i x) + (↑u⁻¹ : R) • B (A (j (i x))) = x
    have e : A (j (i x)) = ↑u * A x := by
      rw [h, map_sub, scalar_composite, hu, sub_mul, one_mul, mul_comm (A x)]
    rw [e,h, ← smul_eq_mul, B.map_smul_of_tower, smul_smul, Units.inv_mul, one_smul,
      sub_add_cancel]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {C : Type*} [Group C] [Fintype C]

def fixedSpace (ρ : C →* Module.End R M) : Submodule R M where
  carrier := {x | ∀ g : C, ρ g x = x}
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  zero_mem' := fun g => map_zero (ρ g)
  smul_mem' := by intro r a h g; rw [map_smul, h g]

def fixedAction (ρ : C →* Module.End R M) (f : Module.End R M)
    (hf : ∀ g, Commute f (ρ g)) : Module.End R (fixedSpace ρ) :=
  f.restrict (by
    intro x hx g
    change ρ g (f x) = f x
    rw [← Module.End.mul_apply, ← (hf g).eq, Module.End.mul_apply, hx g])

theorem fixed_trace (ρ : C →* Module.End R M) [Module.Free R (fixedSpace ρ)]
    [Module.Finite R (fixedSpace ρ)] (f : Module.End R M) (hf : ∀ g, Commute f (ρ g)) :
    ∑ g, trace R M (ρ g * f) = (Fintype.card C : R) * trace R (fixedSpace ρ) (fixedAction ρ f hf) := by
  let H := ∑ g : C, ρ g * f
  have hh (x : M) : H x ∈ fixedSpace ρ := by
    intro h
    unfold H
    rw [LinearMap.sum_apply, map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change ρ h (ρ g (f x)) = (ρ (h * g) * f) x
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply]
  let q := H.codRestrict (fixedSpace ρ) hh
  let j := (fixedSpace ρ).subtype
  have e : q.comp j = (Fintype.card C : R) • fixedAction ρ f hf := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change H x.val = (Fintype.card C : R) • f x.val
    unfold H
    rw [LinearMap.sum_apply]
    have ht (g : C) : (ρ g * f) x.val = f x.val := by
      rw [← (hf g).eq, Module.End.mul_apply,x.property g]
    simp only [ht, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [← map_sum]
  change trace R M (j.comp q) = _
  rw [trace_comp_comm', e, map_smul, smul_eq_mul]

end PrimeOrder
