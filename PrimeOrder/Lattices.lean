module
public import PrimeOrder.SelectedTrace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra TensorProduct Finset
namespace PrimeOrder

structure Lat (R G : Type) [CommRing R] [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module R V]
  [free : Module.Free R V]
  [fin : Module.Finite R V]
  ρ : Representation R G V

attribute [instance] Lat.add Lat.mod Lat.free Lat.fin

variable {R G K : Type} [CommRing R] [Group G] [Group K]
  {X Y Z : Lat R G}

abbrev line (R G : Type) [CommRing R] [Group G] : Lat R G :=
  ⟨R,Representation.trivial R G R⟩

abbrev resLat (X : Lat R G) (k : K →* G) : Lat R K := ⟨X.V,X.ρ.comp k⟩

abbrev pairLat (X Y : Lat R G) : Lat R G :=
  ⟨X.V × Y.V,Representation.prod X.ρ Y.ρ⟩

abbrev diagLat (X Y : Lat R G) : Lat R G :=
  ⟨X.V ⊗[R] Y.V,Representation.tprod X.ρ Y.ρ⟩

def intertwines (X Y : Lat R G) (f : X.V →ₗ[R] Y.V) : Prop :=
  ∀ g x, f (X.ρ g x) = Y.ρ g (f x)

theorem eqv_comp {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}
    (hg : intertwines Y Z g) (hf : intertwines X Y f) :
    intertwines X Z (g.comp f) := fun a x => by simp only [comp_apply,hf a,hg a]

theorem eqv_sub {f g : X.V →ₗ[R] Y.V}
    (hf : intertwines X Y f) (hg : intertwines X Y g) :
    intertwines X Y (f-g) := fun a x => by simp only [LinearMap.sub_apply,hf a,hg a,map_sub]

theorem eqv_tensor {U W : Lat R G} {f : X.V →ₗ[R] Y.V} {g : U.V →ₗ[R] W.V}
    (hf : intertwines X Y f) (hg : intertwines U W g) :
    intertwines (diagLat X U) (diagLat Y W) (TensorProduct.map f g) := by
  intro a z
  change TensorProduct.map f g (TensorProduct.map (X.ρ a) (U.ρ a) z) =
    TensorProduct.map (Y.ρ a) (W.ρ a) (TensorProduct.map f g z)
  induction z using TensorProduct.inductionOn with
  | tmul x u => simp only [map_tmul,hf a,hg a]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

def latProj (X : Lat R G) : Prop :=
  Module.Projective (MonoidAlgebra R G) X.ρ.asModule

def through (X Y : Lat R G) (f : X.V →ₗ[R] Y.V) : Prop :=
  ∃ (P : Lat R G) (i : X.V →ₗ[R] P.V) (j : P.V →ₗ[R] Y.V),
    latProj P ∧ intertwines X P i ∧ intertwines P Y j ∧ ∀ x, j (i x) = f x

variable [Fintype G]

theorem lat_norm (X : Lat R G) : latProj X ↔
    ∃ D : Module.End R X.V, ∀ x, ∑ g : G, X.ρ g (D (X.ρ g⁻¹ x)) = x := by
  let S := MonoidAlgebra R G
  let V := X.ρ.asModule
  let e := X.ρ.asModuleEquiv
  have he (g : G) (x : V) : e (of R G g • x) = X.ρ g (e x) := by
    rw [show e = _ from rfl,Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of]
  constructor
  · intro h
    obtain ⟨D,hD⟩ := projective_norm (R := R) (G := G) (V := V) h
    refine ⟨e.conj D,fun x => ?_⟩
    have hh := congrArg e (hD (e.symm x))
    rw [map_sum,e.apply_symm_apply] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro g _
    rw [he,LinearEquiv.conj_apply_apply,Representation.asModuleEquiv_symm_map_rho]
  · rintro ⟨D,hD⟩
    have : Module.Free R V := Module.Free.of_equiv e.symm
    let F := Finsupp.linearCombination S (_root_.id : V → V)
    have hs : Function.Surjective (F.restrictScalars R) :=
      Finsupp.linearCombination_surjective _ Function.surjective_id
    obtain ⟨s,hs'⟩ := Module.projective_lifting_property (F.restrictScalars R) (e.symm.conj D) hs
    let L : V →ₗ[S] (V →₀ S) :=
      { toFun x := ∑ g : G, of R G g • s (of R G g⁻¹ • x)
        map_add' x y := by simp only [smul_add,map_add,sum_add_distrib]
        map_smul' a x := by
          change (∑ g : G, of R G g • s (of R G g⁻¹ • a • x)) =
            a • ∑ g : G, of R G g • s (of R G g⁻¹ • x)
          induction a using MonoidAlgebra.induction_on with
          | of h =>
            rw [smul_sum]
            symm
            apply Fintype.sum_equiv (Equiv.mulLeft h)
            intro g
            change _ = of R G (h*g) • s (of R G (h*g)⁻¹ • of R G h • x)
            rw [← mul_smul,← mul_smul,← map_mul,← map_mul,mul_inv_rev,inv_mul_cancel_right]
          | add a b ha hb => simp only [add_smul,smul_add,map_add,sum_add_distrib,ha,hb]
          | smul r a ha =>
            simp only [smul_assoc,smul_comm (of R G _) r,map_smul,← smul_sum,ha] }
    refine ⟨L,fun x => e.injective ?_⟩
    change e (F (∑ g : G, of R G g • s (of R G g⁻¹ • x))) = e x
    have hF (y : V) : F (s y) = e.symm (D (e y)) := DFunLike.congr_fun hs' y
    rw [map_sum,map_sum]
    simp only [map_smul,hF,he,LinearEquiv.apply_symm_apply,hD]

theorem lat_lift (h : latProj X) {f : X.V →ₗ[R] Y.V} {q : Z.V →ₗ[R] Y.V}
    (hf : intertwines X Y f) (hq : intertwines Z Y q) (hs : Function.Surjective q) :
    ∃ l : X.V →ₗ[R] Z.V, intertwines X Z l ∧ ∀ x, q (l x) = f x := by
  obtain ⟨D,hD⟩ := (lat_norm X).mp h
  obtain ⟨s,he⟩ := Module.projective_lifting_property q (f.comp D) hs
  let l := ∑ g : G, (Z.ρ g).comp (s.comp (X.ρ g⁻¹))
  refine ⟨l,fun a x => ?_,fun x => ?_⟩
  · unfold l
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro g
    simp only [Equiv.coe_mulLeft,comp_apply,mul_inv_rev,map_mul,Module.End.mul_apply,
      Representation.inv_self_apply]
  · have he' (y) : q (s y) = f (D y) := DFunLike.congr_fun he y
    unfold l
    rw [LinearMap.sum_apply,map_sum]
    simp only [comp_apply,hq _ _,he',← hf _ _]
    rw [← map_sum,hD]

theorem tensor_projective (X Y : Lat R G) (h : latProj X) : latProj (diagLat X Y) := by
  obtain ⟨D,hD⟩ := (lat_norm X).mp h
  apply (lat_norm _).mpr
  refine ⟨TensorProduct.map D LinearMap.id,fun z => ?_⟩
  change (∑ g : G, TensorProduct.map (X.ρ g) (Y.ρ g)
    (TensorProduct.map D LinearMap.id (TensorProduct.map (X.ρ g⁻¹) (Y.ρ g⁻¹) z))) = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,sum_add_distrib,hx,hy]
  | tmul x y => simp only [map_tmul,id_apply,Representation.self_inv_apply,← sum_tmul,hD]

end PrimeOrder
