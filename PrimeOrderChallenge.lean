module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
section   noncomputable section   open Finset MonoidAlgebra   namespace PrimeOrder
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {G : Type*} [Group G] [Fintype G]
def classSet (s : G) : Finset G := by
  classical
  exact univ.filter fun x => IsConj s x
def epsilon (s : G) (w : MonoidAlgebra R G) : R :=
  ∑ x ∈ classSet s, w.coeff x
def aug (w : MonoidAlgebra R G) : R := ∑ x, w.coeff x
end PrimeOrder   end   end   section   noncomputable section   open MonoidAlgebra Finset   namespace PrimeOrder
variable {R U W : Type*} [CommRing R] [CommGroup U] [AddCommGroup W] [Module R W] [Module (MonoidAlgebra R U) W] [IsScalarTower R (MonoidAlgebra R U) W]
def act (R U W : Type*) [CommRing R] [CommGroup U] [AddCommGroup W] [Module R W]
    [Module (MonoidAlgebra R U) W] [IsScalarTower R (MonoidAlgebra R U) W] :
    U →* (Module.End R W)ˣ :=
  MonoidHom.toHomUnits ((Algebra.lsmul R R W (A := MonoidAlgebra R U)).toRingHom.toMonoidHom.comp
    (of R U))
end PrimeOrder   end   end   section   noncomputable section   open LinearMap   namespace PrimeOrder
variable {R S L P : Type*} [CommRing R] [Ring S] [Algebra R S] [Module S R] [IsScalarTower R S R] [AddCommGroup L] [Module S L] [Module R L] [IsScalarTower R S L] [AddCommGroup P] [Module S P]
variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {C : Type*} [Group C] [Fintype C]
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
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra   namespace PrimeOrder
variable {S W P F : Type*} [Ring S] [AddCommGroup W] [Module S W] [AddCommGroup P] [Module S P] [Module.Projective S P] [AddCommGroup F] [Module S F] [Module.Projective S F]
variable {p : ℕ} [hp : Fact p.Prime] {U : Type*} [CommGroup U] [Fintype U] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module (MonoidAlgebra ℤ_[p] U) V] [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] U) V] [Module.Free ℤ_[p] V]
def indecomposable {R H M : Type*} [CommRing R] [Group H] [AddCommGroup M] [Module R M]
    (ρ : H →* Module.End R M) : Prop :=
  ∀ X Y : Submodule R M, IsCompl X Y →
    (∀ h, X ≤ X.comap (ρ h)) → (∀ h, Y ≤ Y.comap (ρ h)) → X = ⊥ ∨ Y = ⊥
end PrimeOrder   end   end   section   noncomputable section   open LinearMap   namespace PrimeOrder
variable {S : Type*} [Ring S]
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module S X] [Module S Y]
def factors (f : X →ₗ[S] Y) : Prop :=
  ∃ i : X →ₗ[S] (Y →₀ S), ∀ x, Finsupp.linearCombination S (id : Y → Y) (i x) = f x
theorem factors_of_projective {P : Type*} [AddCommGroup P] [Module S P] [Module.Projective S P]
    (i : X →ₗ[S] P) (j : P →ₗ[S] Y) : factors (j.comp i) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination S (id : Y → Y)) j
    (Finsupp.linearCombination_surjective _ Function.surjective_id)
  exact ⟨s.comp i,fun x => DFunLike.congr_fun hs (i x)⟩
theorem factors_comp {Z : Type*} [AddCommGroup Z] [Module S Z] (f : X →ₗ[S] Y)
    (h : factors f) (g : Y →ₗ[S] Z) (k : X →ₗ[S] X) : factors (g.comp (f.comp k)) := by
  obtain ⟨i,hi⟩ := h
  let j := Finsupp.linearCombination S (id : Y → Y)
  have he : f = j.comp i := LinearMap.ext fun x => (hi x).symm
  rw [he]
  exact factors_of_projective (i.comp k) (g.comp j)
theorem factors_add {f g : X →ₗ[S] Y} (hf : factors f) (hg : factors g) : factors (f+g) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun x => by rw [LinearMap.add_apply,map_add,hi,hj,LinearMap.add_apply]⟩
end PrimeOrder   end   end   section   noncomputable section   open MonoidAlgebra Module.End   namespace PrimeOrder
variable {G : Type*} [Group G] [Fintype G]
theorem corollary4 (w : (MonoidAlgebra ℤ G)ˣ) (hw : 0 < orderOf w) :
    (∀ s : G, ¬ orderOf s ∣ orderOf w → epsilon s (w : MonoidAlgebra ℤ G) = 0) ∧
    (aug (w : MonoidAlgebra ℤ G) = 1 → 1 < orderOf w →
      (w : MonoidAlgebra ℤ G).coeff 1 = 0) := by sorry
end PrimeOrder   end   end   section   noncomputable section   open Function Finset MonoidAlgebra   namespace PrimeOrder
variable {G : Type*} [Group G] [Fintype G]
open scoped Classical
def fibre (s : G) (k : ℕ) (w : MonoidAlgebra ℤ G) : ℤ :=
  ∑ g : G, if g^k ∈ classSet s then w.coeff g else 0
end PrimeOrder   end   end   section   noncomputable section   open Finset MonoidAlgebra   open scoped Classical   namespace PrimeOrder
variable {G : Type*} [Group G] [Fintype G]
def selected (w : MonoidAlgebra ℤ G) (a : G) : Prop :=
  ∀ s : G, epsilon s w = if a ∈ classSet s then 1 else 0
end PrimeOrder   end   end   section   noncomputable section   open MonoidAlgebra Representation   namespace PrimeOrder
variable {G T : Type*} [Group G] [Group T] [IsCyclic T]
def rationalize : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G :=
  mapRingHom G (Int.castRingHom ℚ)
end PrimeOrder   end   end   section   noncomputable section   open MonoidAlgebra   namespace PrimeOrder
variable {U : Type*} [CommGroup U] [Fintype U] {p : ℕ} [hp : Fact p.Prime]
def projectiveOn (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [Module (MonoidAlgebra R U) W] (H : Subgroup U) : Prop :=
  letI := Module.compHom W (mapDomainAlgHom R R H.subtype).toRingHom
  Module.Projective (MonoidAlgebra R H) W
variable {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module (MonoidAlgebra ℤ_[p] U) W] [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] U) W] [Module.Finite ℤ_[p] W]
variable [Module.Free ℤ_[p] W]
theorem lemma3 (v : U) (hv : orderOf v = Fintype.card U)
    {b : ℕ} (hc : Fintype.card U = p^(b+1))
    (h : Module.Projective (MonoidAlgebra ℤ_[p] U) W ∨
      projectiveOn ℤ_[p] W (Subgroup.zpowers (v^(p^b)))) :
    Module.Free (MonoidAlgebra ℤ_[p] U) W ∧
    ∀ z : U, z ≠ 1 → ∀ B : (Module.End ℤ_[p] W)ˣ, Nat.Coprime p (orderOf B) →
      (∀ g : U, Commute (act ℤ_[p] U W g) B) →
      LinearMap.trace ℤ_[p] W (↑(act ℤ_[p] U W z * B) : Module.End ℤ_[p] W) = 0 := by sorry
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra Finset   open scoped Classical   namespace PrimeOrder
variable {G V : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]
variable {C T N P : Type*} [Group C] [Fintype C] [Group T] [Fintype T] [AddCommGroup N] [Module ℤ_[p] N] [Module.Free ℤ_[p] N] [Module.Finite ℤ_[p] N] [AddCommGroup P] [Module ℤ_[p] P] [Module.Free ℤ_[p] P] [Module.Finite ℤ_[p] P]
omit [Fintype C] [Fintype T] [Module.Free ℤ_[p] N] [Module.Finite ℤ_[p] N] in
theorem commute_factors (ν : Representation ℤ_[p] (C × T) N) (x : T) (s : C) :
    Commute (ν (1,x)) ((ν.comp (MonoidHom.inl C T)) s) := by
  change ν (1,x) * ν (s,1) = ν (s,1) * ν (1,x)
  rw [← map_mul,← map_mul]; simp
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra Finset   open scoped Classical   namespace PrimeOrder
variable {G T : Type*} [Group G] [CommGroup T]
abbrev centralGroup (g : G) := Subgroup.centralizer ({g} : Set G)
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra Representation   open scoped Classical   namespace PrimeOrder
universe u
variable {T C : Type*} [CommGroup T] [Group C] {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
def fixedRep (ν : Representation ℤ_[p] (C × T) V) :
    Representation ℤ_[p] T (fixedSpace (ν.comp (MonoidHom.inl C T))) where
  toFun x := fixedAction (ν.comp (MonoidHom.inl C T)) (ν (1,x)) (commute_factors ν x)
  map_one' := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change ν 1 y.val = y.val
    rw [map_one]; rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ν (1,x*y) z.val = (ν (1,x) * ν (1,y)) z.val
    rw [← map_mul]; simp
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra TensorProduct Finset   namespace PrimeOrder
structure Lat (R G : Type) [CommRing R] [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module R V]
  [free : Module.Free R V]
  [fin : Module.Finite R V]
  ρ : Representation R G V
attribute [instance] Lat.add Lat.mod Lat.free Lat.fin
variable {R G K : Type} [CommRing R] [Group G] [Group K] {X Y Z : Lat R G}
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
end PrimeOrder   end   end   section   noncomputable section   open LinearMap TensorProduct   namespace PrimeOrder
variable {R G K : Type} [CommRing R] [Group G] [Group K] {X Y Z U V W : Lat R G}
structure SES (X Y : Lat R G) where
  M : Lat R G
  q : M.V →ₗ[R] X.V
  j : Y.V →ₗ[R] M.V
  eqQ : intertwines M X q
  eqJ : intertwines Y M j
  onto : Function.Surjective q
  mono : Function.Injective j
  ex : ∀ x, q x = 0 ↔ ∃ y, j y = x
theorem ses_zero (A : SES X Y) (y) : A.q (A.j y) = 0 := (A.ex _).mpr ⟨y,rfl⟩
theorem ses_split (A : SES X Y) :
    ∃ (s : X.V →ₗ[R] A.M.V) (r : A.M.V →ₗ[R] Y.V),
      (∀ x, A.q (s x) = x) ∧ (∀ y, r (A.j y) = y) ∧ ∀ z, A.j (r z) = z - s (A.q z) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property A.q LinearMap.id A.onto
  have hs' (x) : A.q (s x) = x := DFunLike.congr_fun hs x
  let f := LinearMap.id - s.comp A.q
  have hf (x) : f x ∈ A.j.range := by
    apply (A.ex _).mp
    change A.q (x - s (A.q x)) = 0
    rw [map_sub,hs',sub_self]
  let r := (LinearEquiv.ofInjective _ A.mono).symm.toLinearMap.comp (f.codRestrict _ hf)
  have hr (z) : A.j (r z) = z - s (A.q z) :=
    LinearEquiv.ofInjective_symm_apply _ (h := A.mono) ((f.codRestrict _ hf) z)
  exact ⟨s,r,hs',fun y => A.mono (by rw [hr,ses_zero,map_zero,sub_zero]),hr⟩
def sq (A : SES X Y) (B : SES U V) (f : X.V →ₗ[R] U.V) (g : Y.V →ₗ[R] V.V) : Prop :=
  ∃ m : A.M.V →ₗ[R] B.M.V, intertwines A.M B.M m ∧
    (∀ z, B.q (m z) = f (A.q z)) ∧ ∀ y, m (A.j y) = B.j (g y)
theorem sq_eqv {A : SES X Y} {B : SES U V} {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V}
    (h : sq A B f g) : intertwines Y V g := by
  obtain ⟨m,hm,_,hj⟩ := h
  intro a y
  apply B.mono
  rw [← hj,A.eqJ,hm,B.eqJ,hj]
def resSES (A : SES X Y) (k : K →* G) : SES (resLat X k) (resLat Y k) where
  M := resLat A.M k
  q := A.q
  j := A.j
  eqQ a := A.eqQ (k a)
  eqJ a := A.eqJ (k a)
  onto := A.onto
  mono := A.mono
  ex := A.ex
def tensorSES (A : SES X Y) (U : Lat R G) : SES (diagLat X U) (diagLat Y U) where
  M := diagLat A.M U
  q := TensorProduct.map A.q LinearMap.id
  j := TensorProduct.map A.j LinearMap.id
  eqQ := eqv_tensor A.eqQ (fun _ _ => rfl)
  eqJ := eqv_tensor A.eqJ (fun _ _ => rfl)
  onto := by
    obtain ⟨s,r,hs,_,_⟩ := ses_split A
    intro x
    refine ⟨TensorProduct.map s LinearMap.id x,?_⟩
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul,id_apply,hs]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  mono := by
    obtain ⟨s,r,_,hr,_⟩ := ses_split A
    apply Function.LeftInverse.injective (g := TensorProduct.map r LinearMap.id)
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul,id_apply,hr]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  ex := by
    obtain ⟨s,r,_,_,hr⟩ := ses_split A
    intro z
    constructor
    · intro hz
      refine ⟨TensorProduct.map r LinearMap.id z,?_⟩
      have hh (w : A.M.V ⊗[R] U.V) :
          TensorProduct.map A.j LinearMap.id (TensorProduct.map r LinearMap.id w) =
          w - TensorProduct.map s LinearMap.id (TensorProduct.map A.q LinearMap.id w) := by
        induction w using TensorProduct.inductionOn with
        | tmul x y => simp only [map_tmul,id_apply,hr,sub_tmul]
        | add x y hx hy => simp only [map_add,hx,hy]; exact sub_add_sub_comm _ _ _ _
      rw [hh,hz,map_zero,sub_zero]
    · rintro ⟨y,rfl⟩
      change TensorProduct.map A.q LinearMap.id (TensorProduct.map A.j LinearMap.id y) = 0
      induction y using TensorProduct.inductionOn with
      | tmul x y => simp only [map_tmul,ses_zero,zero_tmul]
      | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
end PrimeOrder   end   end   section   noncomputable section   open LinearMap TensorProduct   namespace PrimeOrder
variable {R G K : Type} [CommRing R] [Group G] [Group K] {X Y Z U V W : Lat R G} {n m : ℕ}
/-- An extension with n+1 middle terms, indexed from the right. The
intermediate objects are the images of the differentials. -/
abbrev Extension : ℕ → Lat R G → Lat R G → Type 1
  | 0, X, Y => SES X Y
  | n+1, X, Y => Σ Z : Lat R G, SES X Z × Extension n Z Y
def links : {n : ℕ} → {X Y U V : Lat R G} → Extension n X Y → Extension n U V →
    (X.V →ₗ[R] U.V) → (Y.V →ₗ[R] V.V) → Prop
  | 0, _, _, _, _, A, B, f, g => sq A B f g
  | _+1, _, _, _, _, A, B, f, g => ∃ b, sq A.2.1 B.2.1 f b ∧ links A.2.2 B.2.2 b g
def allProj : {n : ℕ} → {X Y : Lat R G} → Extension n X Y → Prop
  | 0, _, _, A => latProj A.M
  | _+1, _, _, A => latProj A.2.1.M ∧ allProj A.2.2
def resExt (k : K →* G) : {n : ℕ} → {X Y : Lat R G} → Extension n X Y →
    Extension n (resLat X k) (resLat Y k)
  | 0, _, _, A => resSES A k
  | _+1, _, _, A => ⟨_,resSES A.2.1 k,resExt k A.2.2⟩
def tensorExt (Z : Lat R G) : {n : ℕ} → {X Y : Lat R G} → Extension n X Y →
    Extension n (diagLat X Z) (diagLat Y Z)
  | 0, _, _, A => tensorSES A Z
  | _+1, _, _, A => ⟨_,tensorSES A.2.1 Z,tensorExt Z A.2.2⟩
def splice (B : Extension m Y Z) : {n : ℕ} → {X : Lat R G} → Extension n X Y →
    Extension (m+1+n) X Z
  | 0, _, A => ⟨_,A,B⟩
  | _+1, _, A => ⟨_,A.2.1,splice B A.2.2⟩
theorem links_eqv {A : Extension n X Y} {B : Extension n U V}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} (a : links A B f g) :
    intertwines Y V g := by
  induction n generalizing X U with
  | zero => exact sq_eqv a
  | succ n ih => obtain ⟨_,_,t⟩ := a; exact ih t
end PrimeOrder   end   end   section   noncomputable section   open MonoidAlgebra Representation LinearMap   namespace PrimeOrder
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
      rw [mem_ker,LinearMap.sub_apply,id_apply,normLine_fixed,sub_self]
    · intro x hx
      rw [mem_ker,LinearMap.sub_apply,id_apply,sub_eq_zero] at hx
      refine ⟨x.coeff v,?_⟩
      ext g
      rw [normLine_coeff, coeff_of_leftRegular_of_generator v hv x hx g]
  · rw [← FiniteCyclicGroup.coinvariantsKer_eq_range _ v hv,
      FiniteCyclicGroup.coinvariantsKer_leftRegular_eq_ker]
    rfl
end PrimeOrder   end   end   section   noncomputable section   open LinearMap TensorProduct MonoidAlgebra Representation Finset   open scoped Classical   namespace PrimeOrder
variable {G T R : Type} [Group G] [CommGroup T] [Fintype T] [CommRing R]
abbrev orbitLat (R : Type) [CommRing R] (r : G →* T) : Lat R G :=
  ⟨MonoidAlgebra R T,(leftRegular R T).comp r⟩
variable [IsDomain R] [IsPrincipalIdealRing R]
abbrev augLat (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) : Lat R G :=
  ⟨(regularAug R T).ker,((orbitLat R r).ρ).subrepresentation (regularAug R T).ker
    (fun g x hx => (regularAug_fixed x (r g)).trans hx)⟩
def cyclePeriod (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) :
    Extension 1 (line R G) (line R G) := by
  have e := periodic_exact (R := R) t ht
  have hi := e.1
  have hj := e.2.1
  have hk := e.2.2.1
  have hq := e.2.2.2
  let d := leftRegular R T t - LinearMap.id
  have hd (z) : d z ∈ (regularAug R T).ker := by rw [← hk]; exact ⟨z,rfl⟩
  refine ⟨augLat R r,⟨orbitLat R r,regularAug R T,(regularAug R T).ker.subtype,
    fun g z => regularAug_fixed z (r g),fun _ _ => rfl,hq,Subtype.val_injective,?_⟩,
    ⟨orbitLat R r,d.codRestrict _ hd,normLine R T,?_,fun g z => (normLine_fixed z (r g)).symm,?_,hi,?_⟩⟩
  · intro x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  · intro g x
    apply Subtype.ext
    change d (leftRegular R T (r g) x) = leftRegular R T (r g) (d x)
    unfold d
    rw [LinearMap.sub_apply,id_apply,LinearMap.sub_apply,id_apply,map_sub,
      ← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm]
  · intro z
    have hz : z.val ∈ d.range := (show (regularAug R T).ker ≤ d.range from hk.ge) z.property
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Subtype.ext hx⟩
  · intro x
    change (⟨d x,hd x⟩ : (regularAug R T).ker) = 0 ↔ x ∈ (normLine R T).range
    rw [hj,mem_ker]
    exact Subtype.ext_iff
def periodicRef (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) :
    (n : ℕ) → Extension (2*n+1) (line R G) (line R G)
  | 0 => cyclePeriod R r t ht
  | n+1 => splice (periodicRef R r t ht n) (cyclePeriod R r t ht)
end PrimeOrder   end   end   section   noncomputable section   open LinearMap TensorProduct   namespace PrimeOrder
variable {R G K : Type} [CommRing R] [Group G] [Group K] {X Y Z U : Lat R G} {n m : ℕ}
abbrev Loop (R G : Type) [CommRing R] [Group G] (n : ℕ) :=
  Extension n (line R G) (line R G)
abbrev unitTensor (X : Lat R G) := diagLat (line R G) X
abbrev onLine {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) : R ⊗[R] M →ₗ[R] R ⊗[R] N :=
  TensorProduct.map LinearMap.id f
theorem line_reduce (X : Lat R G) :
    intertwines (unitTensor X) X (TensorProduct.lid R X.V).toLinearMap := by
  intro g z
  change TensorProduct.lid R X.V (TensorProduct.map LinearMap.id (X.ρ g) z) =
    X.ρ g (TensorProduct.lid R X.V z)
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add,hx,hy]
theorem line_insert (X : Lat R G) :
    intertwines X (unitTensor X) (TensorProduct.lid R X.V).symm.toLinearMap := by
  intro a x
  apply (TensorProduct.lid R X.V).injective
  have e := line_reduce X a ((TensorProduct.lid R X.V).symm x)
  simpa only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using e.symm
def compareAt (P A : Loop R G n) (X : Lat R G) (f : Module.End R X.V) : Prop :=
  links (tensorExt X P) (tensorExt X A) LinearMap.id (onLine f)
theorem compare_eqv {P A : Loop R G n} {f : Module.End R X.V}
    (h : compareAt P A X f) : intertwines X X f := by
  have hh := eqv_comp (line_reduce X) (eqv_comp (links_eqv h) (line_insert X))
  have e : (TensorProduct.lid R X.V).toLinearMap.comp
      ((onLine f).comp (TensorProduct.lid R X.V).symm.toLinearMap) = f := by
    apply LinearMap.ext
    intro x
    simp [onLine]
  rw [← e]
  exact hh
def bottomSection {n : ℕ} {X Y : Lat R G} (A : Extension n X Y) : Prop :=
  Nat.casesOn (motive := fun k => ∀ {Y}, Extension k X Y → Prop) n
    (fun A => ∃ s : X.V →ₗ[R] A.M.V, intertwines X A.M s ∧ ∀ x, A.q (s x) = x)
    (fun _ _ A => ∃ s : X.V →ₗ[R] A.2.1.M.V, intertwines X A.2.1.M s ∧ ∀ x, A.2.1.q (s x) = x) A
end PrimeOrder   end   end   section   noncomputable section   open LinearMap   open scoped Classical   namespace PrimeOrder
variable {R G T : Type} [CommRing R] [Group G] [Fintype G] [CommGroup T] [Fintype T] {n : ℕ}
variable [IsDomain R] [IsPrincipalIdealRing R]
/-- Comparison for a positive even number 2(n+1) of middle terms.
The product uses the literal splice of the two periodic references. -/
theorem lemma5 (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (n : ℕ) (A : Loop R G (2*n+1)) :
    let P := periodicRef R r t ht n
    (∀ X : Lat R G, latProj (resLat X r.ker.subtype) →
      allProj (tensorExt X P) ∧ (∃ a, compareAt P A X a) ∧ compareAt P P X 1 ∧
      (bottomSection A → compareAt P A X 0) ∧
      ∀ a, compareAt P A X a →
        intertwines X X a ∧
        (∀ b, compareAt P A X b → through X X (a-b)) ∧
        (∀ K : Subgroup G, allProj (tensorExt (resLat X K.subtype)
            (periodicRef R (r.comp K.subtype) t ht n)) ∧
          compareAt (periodicRef R (r.comp K.subtype) t ht n)
            (resExt K.subtype A) (resLat X K.subtype) a) ∧
        (∀ Y : Lat R G, latProj (resLat Y r.ker.subtype) →
          ∀ b, compareAt P A Y b → ∀ f, intertwines X Y f →
            through X Y (f.comp a - b.comp f)) ∧
        (∀ B, links A B LinearMap.id LinearMap.id → compareAt P B X a) ∧
        (allProj A → ∃ b : Module.End R X.V, intertwines X X b ∧
          through X X (1-b*a) ∧ through X X (1-a*b)) ∧
        (∀ (m : ℕ) (B : Loop R G (2*m+1)) b, compareAt (periodicRef R r t ht m) B X b →
          compareAt (splice (periodicRef R r t ht m) P) (splice B A) X (b*a))) ∧
    (∀ B : Loop R G (2*n+1), ∃ D : Loop R G (2*n+1),
      ∀ X : Lat R G, latProj (resLat X r.ker.subtype) →
        ∃ a b, compareAt P A X a ∧ compareAt P B X b ∧ compareAt P D X (a-b)) := by sorry
end PrimeOrder   end   end   section   noncomputable section   open Function LinearMap   namespace PrimeOrder
universe u
theorem lemma7 {E : Type u} [Group E] [Finite E] {p : ℕ} [Fact p.Prime]
    (W J : Subgroup E) (hc : W ≤ Subgroup.center E) (hp : Nat.card W = p)
    (hd : Disjoint W J) :
    ∃ (n : ℕ) (M : ℕ → Type u) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module ℤ_[p] (M i))
      (ρ : ∀ i, Representation ℤ_[p] E (M i))
      (D : ∀ i, M (i+1) →ₗ[ℤ_[p]] M i)
      (j : ℤ_[p] →ₗ[ℤ_[p]] M (n+1)) (a : M 0 ≃ₗ[ℤ_[p]] ℤ_[p]) (s : ℤ_[p] →ₗ[ℤ_[p]] M 1),
      Even (n+1) ∧ 0 < n+1 ∧
      (∀ i ≤ n+1, Module.Finite ℤ_[p] (M i) ∧ Module.Free ℤ_[p] (M i)) ∧
      (∀ i ≤ n, Module.Free (MonoidAlgebra ℤ_[p] W)
        (Representation.asModule ((ρ (i+1)).comp W.subtype))) ∧
      Injective j ∧ LinearMap.range j = ker (D n) ∧
      (∀ i < n, LinearMap.range (D (i+1)) = ker (D i)) ∧ Surjective (D 0) ∧
      (∀ g x, ρ (n+1) g (j x) = j x) ∧ (∀ g x, a (ρ 0 g x) = a x) ∧
      (∀ i ≤ n, ∀ g x, D i (ρ (i+1) g x) = ρ i g (D i x)) ∧
      (∀ x, a (D 0 (s x)) = x) ∧ ∀ g ∈ J, ∀ x, ρ 1 g (s x) = s x := by sorry
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra   open scoped Classical   namespace PrimeOrder
variable {R G : Type} [CommRing R] [Group G] {X Y Z : Lat R G}
def groupMap {f : X.V →ₗ[R] Y.V} (h : intertwines X Y f) :
    X.ρ.asModule →ₗ[MonoidAlgebra R G] Y.ρ.asModule where
  toFun x := Y.ρ.asModuleEquiv.symm (f (X.ρ.asModuleEquiv x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by
    change Y.ρ.asModuleEquiv.symm (f (X.ρ.asModuleEquiv (a • x))) =
      a • Y.ρ.asModuleEquiv.symm (f (X.ρ.asModuleEquiv x))
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of,
        h,Representation.asModuleEquiv_symm_map_rho]
    | add a b ha hb => rw [add_smul,map_add,map_add,map_add,ha,hb,add_smul]
    | smul r a ha => rw [smul_assoc,map_smul,map_smul,map_smul,ha,smul_assoc]
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra Finset   open scoped Classical   namespace PrimeOrder
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Fintype G]
def selectedComponents (N : Lat ℤ_[p] G) (Q : Subgroup G) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (X : I → Lat ℤ_[p] G) (i : ∀ j, (X j).V →ₗ[ℤ_[p]] N.V),
    (∀ j, intertwines (X j) N (i j)) ∧ (∀ j, indecomposable (X j).ρ) ∧
    (∀ j, ¬ latProj (resLat (X j) Q.subtype)) ∧
    ∃ r : ∀ j, N.V →ₗ[ℤ_[p]] (X j).V, (∀ j, intertwines N (X j) (r j)) ∧
      (∀ j v, r j (i j v) = v) ∧ ∀ v : N.V, ∑ j, i j (r j v) = v
variable {C T : Type} [Group C] [CommGroup T] [Fintype C] [Fintype T]
omit [Fintype C] [Fintype T] in
theorem invariants_free (N : Lat ℤ_[p] (C × T)) :
    Module.Free ℤ_[p] (fixedSpace (N.ρ.comp (MonoidHom.inl C T))) := by
  let : Module.IsTorsionFree ℤ_[p] N.V := Module.Free.instIsTorsionFree ℤ_[p] N.V
  exact inferInstance
omit [Fintype C] [Fintype T] in
theorem invariants_finite (N : Lat ℤ_[p] (C × T)) :
    Module.Finite ℤ_[p] (fixedSpace (N.ρ.comp (MonoidHom.inl C T))) := inferInstance
abbrev invariants (N : Lat ℤ_[p] (C × T)) : Lat ℤ_[p] T :=
  { V := _, free := invariants_free N, fin := invariants_finite N, ρ := fixedRep N.ρ }
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra   namespace PrimeOrder
variable {S M N : Type} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
def projectiveIdeal (S M : Type) [Ring S] [AddCommGroup M] [Module S M] :
    Ideal (Module.End S M) where
  carrier := {f | factors f}
  add_mem' := fun h k => factors_add h k
  zero_mem' := ⟨0,by simp⟩
  smul_mem' b _ h := factors_comp _ h b LinearMap.id
instance projectiveIdealTwoSided : (projectiveIdeal S M).IsTwoSided where
  mul_mem_of_left b h := factors_comp _ h LinearMap.id b
abbrev stableRing (S M : Type) [Ring S] [AddCommGroup M] [Module S M] :=
  (Module.End S M) ⧸ (projectiveIdeal S M)
abbrev stableClass (f : Module.End S M) : stableRing S M :=
  Ideal.Quotient.mk (projectiveIdeal S M) f
end PrimeOrder   end   end   section   noncomputable section   open LinearMap MonoidAlgebra   open scoped Classical   namespace PrimeOrder
variable {R G H T : Type} [CommRing R] [Group G] [Group H] [CommGroup T] [Fintype T] {X : Lat R G} {f g : Module.End R X.V} {n : ℕ}
abbrev StEnd (X : Lat R G) := stableRing (MonoidAlgebra R G) X.ρ.asModule
def st {f : Module.End R X.V} (h : intertwines X X f) : StEnd X :=
  stableClass (groupMap h)
theorem eqv_res (a : intertwines X X f) (k : H →* G) :
    intertwines (resLat X k) (resLat X k) f := fun g => a (k g)
variable [Fintype G]
inductive Periods (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) :
    {n : ℕ} → Loop R G n → Prop where
  | basic (m : ℕ) : Periods R r t ht (periodicRef R r t ht m)
  | join {m n : ℕ} {P : Loop R G m} {D : Loop R G n} :
    Periods R r t ht P → Periods R r t ht D → Periods R r t ht (splice P D)
end PrimeOrder   end   end   section   noncomputable section   open LinearMap Finset MonoidAlgebra   open scoped Classical   namespace PrimeOrder
variable {R G T : Type} [CommRing R] [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime] {C D : Subgroup G} {M : Lat ℤ_[p] (G × T)} {N : Lat ℤ_[p] (C × T)}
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
end PrimeOrder   end   end   section   noncomputable section   open LinearMap Finset Function   open scoped Classical   namespace PrimeOrder
variable {H G T : Type} [Group H] [Group G] [CommGroup T] [Fintype T] [Fintype H] [Fintype G] {p : ℕ} [Fact p.Prime]
theorem lemma6 (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (hx : latProj (resLat X r.ker.subtype))
    (hi : indecomposable X.ρ) (Q : Subgroup H) (hc : Q ≤ Subgroup.center H)
    (hq : Nat.card Q = p) (hn : ¬latProj (resLat X Q.subtype)) :
    (∀ f, ∀ hf : intertwines X X f, IsUnit (st (eqv_res hf Q.subtype)) →
      IsUnit (groupMap hf)) ∧
    (∀ K : Subgroup H, Q ≤ K →
      ∀ (n : ℕ) (P A : Loop ℤ_[p] K n), Periods ℤ_[p] (r.comp K.subtype) t ht P →
        ∀ a, ∀ ha : compareAt P A (resLat X K.subtype) a,
          (IsUnit (st (eqv_res (compare_eqv ha) (Q.comap K.subtype).subtype)) →
            IsUnit (st (compare_eqv ha))) ∧
          (st (eqv_res (compare_eqv ha) (Q.comap K.subtype).subtype) = 0 →
            IsNilpotent (st (compare_eqv ha)))) := by sorry
theorem lemma8 (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (hx : latProj (resLat X r.ker.subtype))
    (hi : indecomposable X.ρ) (Q : Subgroup H) (hc : Q ≤ Subgroup.center H)
    (hq : Nat.card Q = p) (hn : ¬latProj (resLat X Q.subtype)) :
    (∀ J : Subgroup H, ¬Q ≤ J → latProj (resLat X J.subtype)) ∧
    (∀ (H' K : Type) [Group H'] [Group K] [Fintype H'] [Fintype K]
        (k : K →* H) (l : K →* H'), Function.Injective k → Function.Injective l →
        ∀ s : H' →* T, r.comp k = s.comp l →
        ∀ (Y : Lat ℤ_[p] H') (W : Subgroup H'), W ≤ Subgroup.center H' → Nat.card W = p →
          latProj (resLat Y s.ker.subtype) → indecomposable Y.ρ → ¬latProj (resLat Y W.subtype) →
          (Q ≤ k.range → W ≤ l.range → W.comap l ≠ Q.comap k) →
          ∀ f : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule,
          ∃ (m : ℕ)
            (i : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (Fin m → MonoidAlgebra ℤ_[p] K))
            (j : (Fin m → MonoidAlgebra ℤ_[p] K) →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule),
            ∀ x, j (i x) = f x) := by sorry
theorem theorem1 (u : (MonoidAlgebra ℤ G)ˣ) (hu : orderOf u = p) (ha : aug u.val = 1) :
    ∃ a : G, orderOf a = p ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * MonoidAlgebra.of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) := by sorry
theorem proposition3 (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u) (ha : aug u.val = 1) :
    ∀ (k : ℤ) (r : ℕ), r.Prime → r ∣ orderOf (u^k) →
      (∀ g : G, fibre g (orderOf (u^k) / r) (u^k).val =
        epsilon g ((u^k).val ^ (orderOf (u^k) / r))) ∧
      ∃ a : G, orderOf a = r ∧ selected ((u^k).val ^ (orderOf (u^k) / r)) a := by sorry
end PrimeOrder   end   end   section   noncomputable section   open LinearMap Finset Function   open scoped Classical   namespace PrimeOrder
variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime]
def centralPoint (g : G) : centralGroup g :=
  ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
variable [Fintype G] [Fintype T]
structure ClassChoice (M : Lat ℤ_[p] (G × T)) (g : G) (τ : T) where
  N : Lat ℤ_[p] (centralGroup g × T)
  P : Lat ℤ_[p] (centralGroup g × T)
  e : M.V ≃ₗ[ℤ_[p]] N.V × P.V
  equiv : intertwines (subgroupAction M (centralGroup g)) (pairLat N P) e.toLinearMap
  parts : selectedComponents N (Subgroup.zpowers (centralPoint g,τ))
  rest : latProj (resLat P (Subgroup.zpowers (centralPoint g,τ)).subtype)
end PrimeOrder   end   end   section   noncomputable section   open LinearMap Finset Function   open scoped Classical   namespace PrimeOrder
variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime] {M : Lat ℤ_[p] (G × T)} {g b : G} {τ : T} (S : ClassChoice M g τ)
theorem classIn_add (x y : S.N.V) : S.e.invFun (x + y, 0) = S.e.invFun (x, 0) + S.e.invFun (y, 0) := by
  apply S.e.injective
  change S.e (S.e.symm (x + y, 0)) = S.e (S.e.symm (x, 0) + S.e.symm (y, 0))
  rw [map_add, S.e.apply_symm_apply, S.e.apply_symm_apply, S.e.apply_symm_apply, Prod.mk_add_mk, add_zero]
theorem classIn_smul (c : ℤ_[p]) (x : S.N.V) : S.e.invFun (c • x, 0) = c • S.e.invFun (x, 0) := by
  apply S.e.injective
  change S.e (S.e.symm (c • x, 0)) = S.e (c • S.e.symm (x, 0))
  rw [map_smul, S.e.apply_symm_apply, S.e.apply_symm_apply, Prod.smul_mk, smul_zero]
abbrev classIn : S.N.V →ₗ[ℤ_[p]] M.V where
  toFun x := S.e.invFun (x, 0)
  map_add' := classIn_add S
  map_smul' := classIn_smul S
abbrev classOut : M.V →ₗ[ℤ_[p]] S.N.V where
  toFun x := (S.e x).1
  map_add' x y := congrArg Prod.fst (S.e.map_add x y)
  map_smul' c x := congrArg Prod.fst (S.e.map_smul c x)
theorem class_inclusion : intertwines S.N (subgroupAction M (centralGroup g)) (classIn S) := by
  intro a x
  apply S.e.injective
  let e := S.e
  change e (e.symm (S.N.ρ a x,0)) = e ((subgroupAction M (centralGroup g)).ρ a (e.symm (x,0)))
  have eq := S.equiv a (e.symm (x,0))
  rw [LinearEquiv.coe_coe,show S.e = e by rfl,e.apply_symm_apply] at eq
  rw [e.apply_symm_apply,eq]
  exact Prod.ext rfl (map_zero (S.P.ρ a)).symm
theorem class_projection : intertwines (subgroupAction M (centralGroup g)) S.N (classOut S) :=
  fun a x => congrArg Prod.fst (S.equiv a x)
abbrev classB := groupMap (project_fixed_eqv (class_projection S))
variable [Fintype G] [Fintype T]
abbrev classA := groupMap (transfer_fixed_eqv (class_inclusion S))
end PrimeOrder   end   end   section   noncomputable section   open LinearMap Finset Function   open scoped Classical   namespace PrimeOrder
variable {G T : Type} [Group G] [CommGroup T] {p : ℕ} [Fact p.Prime] {M : Lat ℤ_[p] (G × T)} {g b : G} {τ : T} (S : ClassChoice M g τ) [Fintype G] [Fintype T]
set_option maxHeartbeats 800000 in
theorem theorem2 (M : Lat ℤ_[p] (G × T)) (hM : latProj (resLat M (MonoidHom.inl G T)))
    (g : G) (hg : g^p = 1) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (hd : p ∣ Fintype.card T) :
    let τ := t ^ (Fintype.card T / p)
    Nonempty (ClassChoice M g τ) ∧
    ∀ S : ClassChoice M g τ,
    factors ((LinearMap.id : Module.End (MonoidAlgebra ℤ_[p] T) (invariants S.N).ρ.asModule) -
      (classB S).comp (classA S)) ∧
    (∀ b : G, b^p = 1 → ¬ IsConj g b → ∀ S' : ClassChoice M b τ,
      factors ((classB S').comp (classA S))) ∧
    (∀ x : T, p ∣ orderOf x →
      (∑ s : centralGroup g, if (centralPoint g,τ) ∈ Subgroup.zpowers (s,x)
        then trace ℤ_[p] M.V (M.ρ (s.val,x)) else 0) =
        (Fintype.card (centralGroup g) : ℤ_[p]) * trace ℤ_[p] _ ((invariants S.N).ρ x)) ∧
    (Fintype.card T = p →
      (∑ c : centralGroup g, if ¬p ∣ orderOf c then trace ℤ_[p] M.V (M.ρ (c.val*g,t)) else 0) =
        (Fintype.card (centralGroup g) : ℤ_[p]) * trace ℤ_[p] _ ((invariants S.N).ρ t)) ∧
    (∀ e : (invariants M).ρ.asModule ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule,
      let L := (invariants S.N).ρ.asModule
      let A := e.toLinearMap.comp (classA S)
      (Module.Projective (MonoidAlgebra ℤ_[p] T) L ∨
        (Module.Projective (MonoidAlgebra ℤ_[p] T) A.ker ∧
          Nonempty (L ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule × A.ker))) ∧
      ((∀ x : T, p ∣ orderOf x → trace ℤ_[p] _ ((invariants S.N).ρ x) = 0) ∨
       (∀ x : T, p ∣ orderOf x → trace ℤ_[p] _ ((invariants S.N).ρ x) = 1)) ∧
      (∀ d : ℕ, Fintype.card T = p^d →
        Subsingleton L ∨ Nonempty (L ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule))) := by sorry
end PrimeOrder   end   end   section   noncomputable section   open LinearMap Finset Function   open scoped Classical   namespace PrimeOrder
variable {E T : Type} [Group E] [CommGroup T] [Fintype E] [Fintype T] {p : ℕ} [Fact p.Prime]
theorem intersection_factor (r : E →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (H H' : Subgroup E) (X : Lat ℤ_[p] H) (Y : Lat ℤ_[p] H')
    (Q : Subgroup H) (W : Subgroup H')
    (cq : Q ≤ Subgroup.center H) (cw : W ≤ Subgroup.center H')
    (hq : Nat.card Q = p) (hw : Nat.card W = p)
    (ix : indecomposable X.ρ) (iy : indecomposable Y.ρ)
    (hx : latProj (resLat X (r.comp H.subtype).ker.subtype))
    (hy : latProj (resLat Y (r.comp H'.subtype).ker.subtype))
    (nx : ¬latProj (resLat X Q.subtype)) (ny : ¬latProj (resLat Y W.subtype))
    (ne : Q.map H.subtype ≠ W.map H'.subtype) :
    let K := H ⊓ H'
    let k : K →* H := Subgroup.inclusion inf_le_left
    let l : K →* H' := Subgroup.inclusion inf_le_right
    ∀ f : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule,
      ∃ (m : ℕ)
        (i : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (Fin m → MonoidAlgebra ℤ_[p] K))
        (j : (Fin m → MonoidAlgebra ℤ_[p] K) →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule),
        ∀ x, j (i x) = f x := by sorry
end PrimeOrder   end   end
