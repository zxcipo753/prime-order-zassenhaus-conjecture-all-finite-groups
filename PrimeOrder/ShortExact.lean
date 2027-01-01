module
public import PrimeOrder.Lattices

@[expose] public section
noncomputable section
open LinearMap TensorProduct
namespace PrimeOrder

variable {R G K : Type} [CommRing R] [Group G] [Group K]
    {X Y Z U V W : Lat R G}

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

theorem sq_comp {A : SES X Y} {B : SES U V} {C : SES Z W}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} {b : U.V →ₗ[R] Z.V} {c : V.V →ₗ[R] W.V}
    (h : sq A B f g) (l : sq B C b c) : sq A C (b.comp f) (c.comp g) := by
  obtain ⟨m,hm,hq,hj⟩ := h
  obtain ⟨n,hn,hq',hj'⟩ := l
  refine ⟨n.comp m,eqv_comp hn hm,fun x => ?_,fun y => ?_⟩
  · rw [comp_apply,hq',hq,comp_apply]
  · rw [comp_apply,hj,hj',comp_apply]

theorem sq_lift [Fintype G] (A : SES X Y) (B : SES U V)
    (h : latProj A.M) {f : X.V →ₗ[R] U.V} (hf : intertwines X U f) :
    ∃ g, sq A B f g := by
  obtain ⟨m,hm,hq⟩ := lat_lift h (eqv_comp hf A.eqQ) B.eqQ B.onto
  obtain ⟨s,r,_,_,hr⟩ := ses_split B
  refine ⟨r.comp (m.comp A.j),m,hm,hq,fun y => ?_⟩
  rw [comp_apply,comp_apply,hr,hq,comp_apply,ses_zero,map_zero,map_zero,sub_zero]

theorem sq_unique [Fintype G] {A : SES X Y} {B : SES U V} (h : latProj A.M)
    {f f' : X.V →ₗ[R] U.V} {g g' : Y.V →ₗ[R] V.V}
    (a : sq A B f g) (b : sq A B f' g') (hf : through X U (f-f')) :
    through Y V (g-g') := by
  obtain ⟨m,hm,hq,hj⟩ := a
  obtain ⟨n,hn,ht,hk⟩ := b
  obtain ⟨P,i,j,hP,hi,hj',he⟩ := hf
  obtain ⟨l,hl,hl'⟩ := lat_lift hP hj' B.eqQ B.onto
  obtain ⟨s,r,_,_,hr⟩ := ses_split B
  let u := m - n - l.comp (i.comp A.q)
  have hu : intertwines A.M B.M u :=
    eqv_sub (eqv_sub hm hn) (eqv_comp hl (eqv_comp hi A.eqQ))
  have heq (z) : B.j (r (u z)) = u z := by
    rw [hr]
    have hz : B.q (u z) = 0 := by
      change B.q (m z - n z - l (i (A.q z))) = 0
      rw [map_sub,map_sub,hq,ht,hl',he,LinearMap.sub_apply,sub_self]
    rw [hz,map_zero,sub_zero]
  refine ⟨A.M,A.j,r.comp u,h,A.eqJ,fun a x => B.mono ?_,fun x => B.mono ?_⟩
  · rw [comp_apply,comp_apply,heq,B.eqJ,heq,hu]
  · rw [comp_apply,heq]
    change m (A.j x) - n (A.j x) - l (i (A.q (A.j x))) = _
    rw [hj,hk,ses_zero,map_zero,map_zero,sub_zero,LinearMap.sub_apply,map_sub]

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

theorem sq_tensor {A : SES X Y} {B : SES U V}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} (h : sq A B f g)
    {b : Z.V →ₗ[R] W.V} (hb : intertwines Z W b) :
    sq (tensorSES A Z) (tensorSES B W) (TensorProduct.map f b) (TensorProduct.map g b) := by
  obtain ⟨m,hm,hq,hj⟩ := h
  refine ⟨TensorProduct.map m b,eqv_tensor hm hb,fun x => ?_,fun y => ?_⟩
  · change TensorProduct.map B.q LinearMap.id (TensorProduct.map m b x) =
      TensorProduct.map f b (TensorProduct.map A.q LinearMap.id x)
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul,id_apply,hq]
    | add x y hx hy => simp only [map_add,hx,hy]
  · change TensorProduct.map m b (TensorProduct.map A.j LinearMap.id y) =
      TensorProduct.map B.j LinearMap.id (TensorProduct.map g b y)
    induction y using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul,id_apply,hj]
    | add x y hx hy => simp only [map_add,hx,hy]

end PrimeOrder
