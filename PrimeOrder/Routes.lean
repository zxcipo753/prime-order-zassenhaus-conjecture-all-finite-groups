module
public import PrimeOrder.BoxExact

@[expose] public section
noncomputable section
open LinearMap Finset
open scoped Classical
namespace PrimeOrder

variable {R G K : Type} [CommRing R] [Group G] [Group K]
  {U V X Y Z : Lat R G} {m n : ℕ}

def segment (U : Lat R G) (D : Module.End R U.V) (P : ℕ → U.V → Prop)
    (l : ℕ) (A : SES X Y) (f : X.V →ₗ[R] U.V) (g : Y.V →ₗ[R] U.V) : Prop :=
  ∃ h : A.M.V →ₗ[R] U.V, intertwines A.M U h ∧ (∀ z, P (l+1) (h z)) ∧
    (∀ z, D (h z) = f (A.q z)) ∧ ∀ y, h (A.j y) = g y

def route (U : Lat R G) (D : Module.End R U.V) (P : ℕ → U.V → Prop) :
    {n : ℕ} → {X Y : Lat R G} → ℕ → Extension n X Y →
      (X.V →ₗ[R] U.V) → (Y.V →ₗ[R] U.V) → Prop
  | 0,_,_,l,A,f,g => segment U D P l A f g
  | _+1,_,_,l,A,f,g => ∃ b, segment U D P l A.2.1 f b ∧ route U D P (l+1) A.2.2 b g

theorem route_splice {D : Module.End R U.V} {P : ℕ → U.V → Prop}
    {l : ℕ} {A : Extension n X Y} {B : Extension m Y Z}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] U.V} {h : Z.V →ₗ[R] U.V}
    (a : route U D P l A f g) (b : route U D P (l+n+1) B g h) :
    route U D P l (splice B A) f h := by
  induction n generalizing X l with
  | zero => exact ⟨_,a,b⟩
  | succ n ih =>
    obtain ⟨c,e,t⟩ := a
    rw [show l+(n+1)+1=l+1+n+1 by omega] at b
    exact ⟨_,e,ih t b⟩

theorem segment_map {D : Module.End R U.V} {P : ℕ → U.V → Prop}
    {E : Module.End R V.V} {L : ℕ → V.V → Prop}
    {l k : ℕ} {A : SES X Y} {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] U.V}
    (a : segment U D P l A f g) (u : U.V →ₗ[R] V.V)
    (hu : ∀ n x, P n x → L (k+n) (u x))
    (hd : ∀ n x, P n x → E (u x) = u (D x))
    (he : ∀ n x, P n x → ∀ g, u (U.ρ g x) = V.ρ g (u x)) :
    segment V E L (k+l) A (u.comp f) (u.comp g) := by
  obtain ⟨h,hh,hp,ed,ej⟩ := a
  refine ⟨u.comp h,fun g x => ?_,fun z => ?_,fun z => ?_,fun y => ?_⟩
  · rw [comp_apply,hh,he _ _ (hp _),comp_apply]
  · rw [add_assoc]
    exact hu _ _ (hp z)
  · rw [comp_apply,hd _ _ (hp _),ed,comp_apply]
  · rw [comp_apply,ej,comp_apply]

theorem route_map {D : Module.End R U.V} {P : ℕ → U.V → Prop}
    {E : Module.End R V.V} {L : ℕ → V.V → Prop}
    {l k : ℕ} {A : Extension n X Y} {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] U.V}
    (a : route U D P l A f g) (u : U.V →ₗ[R] V.V)
    (hu : ∀ n x, P n x → L (k+n) (u x))
    (hd : ∀ n x, P n x → E (u x) = u (D x))
    (he : ∀ n x, P n x → ∀ g, u (U.ρ g x) = V.ρ g (u x)) :
    route V E L (k+l) A (u.comp f) (u.comp g) := by
  induction n generalizing X l with
  | zero => exact segment_map a u hu hd he
  | succ n ih =>
    obtain ⟨b,e,h⟩ := a
    have ht := ih h
    rw [← add_assoc] at ht
    exact ⟨_,segment_map e u hu hd he,ht⟩

theorem route_res {D : Module.End R U.V} {P : ℕ → U.V → Prop}
    {l : ℕ} {A : Extension n X Y} {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] U.V}
    (a : route U D P l A f g) (k : K →* G) :
    route (resLat U k) D P l (resExt k A) f g := by
  induction n generalizing X l with
  | zero =>
    obtain ⟨h,e,hp,hd,hj⟩ := a
    exact ⟨h,fun z => e (k z),hp,hd,hj⟩
  | succ n ih =>
    obtain ⟨b,⟨h,e,hp,hd,hj⟩,t⟩ := a
    exact ⟨b,⟨h,fun z => e (k z),hp,hd,hj⟩,ih t⟩

end PrimeOrder
