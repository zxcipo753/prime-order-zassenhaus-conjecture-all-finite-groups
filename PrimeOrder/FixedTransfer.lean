module
public import PrimeOrder.Selection
public import PrimeOrder.TwoRestrictions

@[expose] public section
noncomputable section
open LinearMap Finset MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {R G T : Type} [CommRing R] [Group G] [CommGroup T]
    {p : ℕ} [Fact p.Prime] {C D : Subgroup G}
    {M : Lat ℤ_[p] (G × T)} {N : Lat ℤ_[p] (C × T)} {P : Lat ℤ_[p] (D × T)}

abbrev subgroupAction (M : Lat ℤ_[p] (G × T)) (C : Subgroup G) :=
  resLat M (C.subtype.prodMap (MonoidHom.id T))

def projectFixed {j : M.V →ₗ[ℤ_[p]] N.V} (h : intertwines (subgroupAction M C) N j) :
    (invariants M).V →ₗ[ℤ_[p]] (invariants N).V :=
  (j.comp (fixedSpace (M.ρ.comp (MonoidHom.inl G T))).subtype).codRestrict _ (by
    intro x c
    change N.ρ (c,1) (j x.val) = j x.val
    rw [← h]
    exact congrArg j (x.property c.val))

theorem project_fixed_eqv {j : M.V →ₗ[ℤ_[p]] N.V} (h : intertwines (subgroupAction M C) N j) :
    intertwines (invariants M) (invariants N) (projectFixed h) := by
  intro t x
  exact Subtype.ext (h (1,t) x.val)

def cosetTerm (M : Lat ℤ_[p] (G × T)) (i : N.V →ₗ[ℤ_[p]] M.V) (q : G ⧸ C) :
    (invariants N).V →ₗ[ℤ_[p]] M.V :=
  (M.ρ (Quotient.out q,1)).comp
    (i.comp (fixedSpace (N.ρ.comp (MonoidHom.inl C T))).subtype)

theorem coset_term_mk {i : N.V →ₗ[ℤ_[p]] M.V} (h : intertwines N (subgroupAction M C) i)
    (a : G) (x : (invariants N).V) :
    cosetTerm M (N := N) i (a : G ⧸ C) x = M.ρ (a,1) (i x.val) := by
  let b := Quotient.out (a : G ⧸ C)
  have hc : a⁻¹ * b ∈ C := QuotientGroup.eq.mp (Quotient.out_eq' _).symm
  let c : C := ⟨_,hc⟩
  have eq : M.ρ (c.val,1) (i x.val) = i x.val := (h (c,1) x.val).symm.trans
    (congrArg i (x.property c))
  change M.ρ (b,1) (i x.val) = _
  have e : (b,(1:T)) = (a,1)*(c.val,1) := by simp [c]
  rw [e,map_mul,Module.End.mul_apply,eq]

theorem coset_term_translate {i : N.V →ₗ[ℤ_[p]] M.V} (h : intertwines N (subgroupAction M C) i)
    (a : G) (q : G ⧸ C) (x : (invariants N).V) :
    cosetTerm M (N := N) i (a • q) x = M.ρ (a,1) (cosetTerm M (N := N) i q x) := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  change cosetTerm M (N := N) i ((a*b : G) : G ⧸ C) x = _
  rw [coset_term_mk h,coset_term_mk h,← Module.End.mul_apply,← map_mul]
  simp

variable [Fintype G]

def transferFixed {i : N.V →ₗ[ℤ_[p]] M.V} (h : intertwines N (subgroupAction M C) i) :
    (invariants N).V →ₗ[ℤ_[p]] (invariants M).V :=
  (∑ q : G ⧸ C, cosetTerm M (N := N) i q).codRestrict _ (by
    intro x g
    change M.ρ (g,1) _ = _
    rw [LinearMap.sum_apply,map_sum]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => (coset_term_translate h g q x).symm)

theorem transfer_fixed_eqv {i : N.V →ₗ[ℤ_[p]] M.V} (h : intertwines N (subgroupAction M C) i) :
    intertwines (invariants N) (invariants M) (transferFixed h) := by
  intro t x
  apply Subtype.ext
  change (∑ q : G ⧸ C, cosetTerm M (N := N) i q) ((invariants N).ρ t x) =
    M.ρ (1,t) ((∑ q : G ⧸ C, cosetTerm M (N := N) i q) x)
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro q _
  have he : i (N.ρ (1,t) x.val) = M.ρ (1,t) (i x.val) := h (1,t) _
  change M.ρ (Quotient.out q,1) (i (N.ρ (1,t) x.val)) =
    M.ρ (1,t) (M.ρ (Quotient.out q,1) (i x.val))
  rw [he,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul]; simp

theorem norm_factor {X Y : Lat R G} {f : X.V →ₗ[R] Y.V}
    (hf : intertwines X Y f) (L : X.V →ₗ[R] Y.V)
    (h : ∀ x, ∑ g : G, Y.ρ g (L (X.ρ g⁻¹ x)) = f x) : factors (groupMap hf) := by
  let A := MonoidAlgebra R G
  let F := Finsupp.linearCombination A (_root_.id : Y.ρ.asModule → Y.ρ.asModule)
  have hs : Function.Surjective (F.restrictScalars R) :=
    Finsupp.linearCombination_surjective _ Function.surjective_id
  have : Module.Free R X.ρ.asModule := Module.Free.of_equiv X.ρ.asModuleEquiv.symm
  obtain ⟨s,hs'⟩ := Module.projective_lifting_property (F.restrictScalars R)
    (Y.ρ.asModuleEquiv.symm.toLinearMap.comp (L.comp X.ρ.asModuleEquiv.toLinearMap)) hs
  let W : X.ρ.asModule →ₗ[A] (Y.ρ.asModule →₀ A) :=
    { toFun x := ∑ g : G, of R G g • s (of R G g⁻¹ • x)
      map_add' x y := by simp only [smul_add,map_add,Finset.sum_add_distrib]
      map_smul' a x := by
        change (∑ g : G, of R G g • s (of R G g⁻¹ • a • x)) =
          a • ∑ g : G, of R G g • s (of R G g⁻¹ • x)
        induction a using MonoidAlgebra.induction_on with
        | of h =>
          rw [Finset.smul_sum]
          symm
          apply Fintype.sum_equiv (Equiv.mulLeft h)
          intro g
          change _ = of R G (h*g) • s (of R G (h*g)⁻¹ • of R G h • x)
          rw [← mul_smul,← mul_smul,← map_mul,← map_mul,mul_inv_rev,inv_mul_cancel_right]
        | add a b ha hb => simp only [add_smul,smul_add,map_add,Finset.sum_add_distrib,ha,hb]
        | smul r a ha =>
          simp only [smul_assoc,smul_comm (of R G _) r,map_smul,← Finset.smul_sum,ha] }
  have hF (x) : F (s x) = Y.ρ.asModuleEquiv.symm (L (X.ρ.asModuleEquiv x)) := DFunLike.congr_fun hs' x
  refine ⟨W,fun x => Y.ρ.asModuleEquiv.injective ?_⟩
  change Y.ρ.asModuleEquiv (F (∑ g : G, of R G g • s (of R G g⁻¹ • x))) = f (X.ρ.asModuleEquiv x)
  simp only [map_sum,map_smul,hF,Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of,
    LinearEquiv.apply_symm_apply,h]

theorem factor_norm {X Y : Lat R G} {f : X.V →ₗ[R] Y.V}
    (hf : intertwines X Y f) (h : factors (groupMap hf)) :
    ∃ L : X.V →ₗ[R] Y.V, ∀ x, ∑ g : G, Y.ρ g (L (X.ρ g⁻¹ x)) = f x := by
  have := Module.Finite.of_restrictScalars_finite R (MonoidAlgebra R G) Y.ρ.asModule
  obtain ⟨n,i,j,e⟩ := finite_factor (S := MonoidAlgebra R G) (N := Y.ρ.asModule) h
  let W := Fin n → MonoidAlgebra R G
  have hp : Module.Projective (MonoidAlgebra R G) W := inferInstance
  obtain ⟨D,hD⟩ := projective_norm (R := R) (G := G) (V := W) hp
  let u := (i.restrictScalars R).comp X.ρ.asModuleEquiv.symm.toLinearMap
  let v := Y.ρ.asModuleEquiv.toLinearMap.comp (j.restrictScalars R)
  have hu (g x) : u (X.ρ g x) = of R G g • u x := by
    simp only [u,comp_apply,restrictScalars_apply,LinearEquiv.coe_coe,
      Representation.asModuleEquiv_symm_map_rho,map_smul]
  have hv (g x) : v (of R G g • x) = Y.ρ g (v x) := by
    simp only [v,comp_apply,restrictScalars_apply,LinearEquiv.coe_coe,map_smul,
      Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of]
  refine ⟨v.comp (D.comp u),fun x => ?_⟩
  simp only [comp_apply,hu,← hv]
  rw [← map_sum,hD]
  exact e x

end PrimeOrder
