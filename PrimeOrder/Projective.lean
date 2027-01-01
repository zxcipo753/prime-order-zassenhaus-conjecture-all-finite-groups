module
public import PrimeOrder.Local

@[expose] public section

noncomputable section
open MonoidAlgebra Finset
namespace PrimeOrder

variable {R U W : Type*} [CommRing R] [CommGroup U] [AddCommGroup W] [Module R W]
    [Module (MonoidAlgebra R U) W] [IsScalarTower R (MonoidAlgebra R U) W]

def act (R U W : Type*) [CommRing R] [CommGroup U] [AddCommGroup W] [Module R W]
    [Module (MonoidAlgebra R U) W] [IsScalarTower R (MonoidAlgebra R U) W] :
    U →* (Module.End R W)ˣ :=
  MonoidHom.toHomUnits ((Algebra.lsmul R R W (A := MonoidAlgebra R U)).toRingHom.toMonoidHom.comp
    (of R U))

theorem act_apply (g : U) (x : W) :
    (↑(act R U W g) : Module.End R W) x = of R U g • x := rfl

theorem conjugation_apply (g : U) (D : Module.End R W) (x : W) :
    conjugation (act R U W g) D x = of R U g • D (of R U g⁻¹ • x) := by
  change (↑(act R U W g) : Module.End R W) (D ((↑(act R U W g)⁻¹ : Module.End R W) x)) = _
  rw [← map_inv, act_apply, act_apply]

variable [Fintype U]

theorem cyclic_sum (v : U) (hv : orderOf v = Fintype.card U)
    (D : Module.End R W) : transfer (conjugation (act R U W v)) (orderOf v) D =
      ∑ g : U, conjugation (act R U W g) D := by
  have hb : Function.Bijective (fun i : Fin (orderOf v) => v ^ i.val) := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
    exact ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h), hv⟩
  unfold transfer
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (Equiv.ofBijective _ hb)
  intro i
  change _ = conjugation (act R U W (v ^ i.val)) D
  rw [map_pow, conjugation_power]
  rfl

theorem free_norm [Module.Finite R W] [Module.Free (MonoidAlgebra R U) W] :
    ∃ D : Module.End R W, ∑ g : U, conjugation (act R U W g) D = 1 := by
  have fin := Module.Finite.of_restrictScalars_finite R (MonoidAlgebra R U) W
  let b := Module.Free.chooseBasis (MonoidAlgebra R U) W
  let f := (basis U R).coord 1
  let D : Module.End R W := ∑ i, (f.comp ((b.coord i).restrictScalars R)).smulRight (b i)
  refine ⟨D, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.sum_apply, Module.End.one_apply]
  simp only [conjugation_apply, D, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, smul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (b.sum_repr x)
  apply sum_congr rfl
  intro i _
  have he (g : U) : f (of R U g⁻¹ • b.coord i x) = (b.coord i x).coeff g := by
    change (single g⁻¹ (1 : R) * b.coord i x).coeff 1 = _
    simp
  simp_rw [he, smul_comm (of R U _), ← smul_assoc]
  rw [← Finset.sum_smul]
  have hc : (∑ g : U, (b.coord i x).coeff g • of R U g) = b.coord i x :=
    (basis U R).sum_repr (b.coord i x)
  rw [hc, Module.Basis.coord_apply]

variable {V : Type*} [AddCommGroup V] [Module R V] [Module (MonoidAlgebra R U) V]
    [IsScalarTower R (MonoidAlgebra R U) V]

def averageLift (f : W →ₗ[R] V) : W →ₗ[MonoidAlgebra R U] V where
  toFun x := ∑ g : U, of R U g • f (of R U g⁻¹ • x)
  map_add' x y := by simp only [smul_add, map_add, sum_add_distrib]
  map_smul' a x := by
    change (∑ g : U, of R U g • f (of R U g⁻¹ • a • x)) =
      a • ∑ g : U, of R U g • f (of R U g⁻¹ • x)
    induction a using MonoidAlgebra.induction_on with
    | of h =>
      rw [smul_sum]
      symm
      apply Fintype.sum_equiv (Equiv.mulLeft h)
      intro g
      change _ = of R U (h*g) • f (of R U (h*g)⁻¹ • of R U h • x)
      rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
    | add a b ha hb => simp only [add_smul, smul_add, map_add, sum_add_distrib, ha, hb]
    | smul r a ha =>
      simp only [smul_assoc, smul_comm (of R U _) r, map_smul, ← smul_sum, ha]

theorem norm_unit_projective [Module.Free R W] (D : Module.End R W)
    (hd : IsUnit (∑ g : U, conjugation (act R U W g) D)) :
    Module.Projective (MonoidAlgebra R U) W := by
  let F := Finsupp.linearCombination (MonoidAlgebra R U) (id : W → W)
  have hF : Function.Surjective (F.restrictScalars R) :=
    Finsupp.linearCombination_surjective _ Function.surjective_id
  obtain ⟨s,hs⟩ := Module.projective_lifting_property (F.restrictScalars R) D hF
  let L := averageLift (U := U) s
  have e : (F.comp L).restrictScalars R = ∑ g : U, conjugation (act R U W g) D := by
    apply LinearMap.ext
    intro x
    change F (∑ g : U, of R U g • s (of R U g⁻¹ • x)) = _
    have he (y : W) : F (s y) = D y := DFunLike.congr_fun hs y
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, he, conjugation_apply]
  have hb : Function.Bijective (F.comp L) := by
    rw [← e] at hd
    exact (Module.End.isUnit_iff ((F.comp L).restrictScalars R)).mp hd
  let E := LinearEquiv.ofBijective (F.comp L) hb
  exact ⟨L.comp E.symm.toLinearMap, fun x => E.apply_symm_apply x⟩

end PrimeOrder
