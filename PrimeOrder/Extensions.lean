module
public import PrimeOrder.ShortExact

@[expose] public section
noncomputable section
open LinearMap TensorProduct
namespace PrimeOrder

variable {R G K : Type} [CommRing R] [Group G] [Group K]
    {X Y Z U V W : Lat R G} {n m : ℕ}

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

theorem links_id (A : Extension n X Y) : links A A LinearMap.id LinearMap.id := by
  induction n generalizing X with
  | zero => exact ⟨LinearMap.id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    exact ⟨LinearMap.id,⟨LinearMap.id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩,ih _⟩

theorem links_eqv {A : Extension n X Y} {B : Extension n U V}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} (a : links A B f g) :
    intertwines Y V g := by
  induction n generalizing X U with
  | zero => exact sq_eqv a
  | succ n ih => obtain ⟨_,_,t⟩ := a; exact ih t

theorem links_comp {A : Extension n X Y} {B : Extension n U V} {C : Extension n Z W}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} {b : U.V →ₗ[R] Z.V} {c : V.V →ₗ[R] W.V}
    (a : links A B f g) (l : links B C b c) : links A C (b.comp f) (c.comp g) := by
  induction n generalizing X U Z with
  | zero => exact sq_comp a l
  | succ n ih =>
    obtain ⟨_,h,t⟩ := a
    obtain ⟨_,k,s⟩ := l
    exact ⟨_,sq_comp h k,ih t s⟩

theorem links_splice {A : Extension n X Y} {B : Extension m Y Z}
    {C : Extension n U V} {D : Extension m V W}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} {b : Z.V →ₗ[R] W.V}
    (a : links A C f g) (l : links B D g b) :
    links (splice B A) (splice D C) f b := by
  induction n generalizing X U with
  | zero => exact ⟨g,a,l⟩
  | succ n ih =>
    obtain ⟨_,h,t⟩ := a
    exact ⟨_,h,ih t⟩

theorem links_tensor {A : Extension n X Y} {B : Extension n U V}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} (a : links A B f g)
    {b : Z.V →ₗ[R] W.V} (hb : intertwines Z W b) :
    links (tensorExt Z A) (tensorExt W B) (TensorProduct.map f b) (TensorProduct.map g b) := by
  induction n generalizing X U with
  | zero => exact sq_tensor a hb
  | succ n ih =>
    obtain ⟨_,h,t⟩ := a
    exact ⟨_,sq_tensor h hb,ih t⟩

theorem links_res (k : K →* G) {A : Extension n X Y} {B : Extension n U V}
    {f : X.V →ₗ[R] U.V} {g : Y.V →ₗ[R] V.V} (a : links A B f g) :
    links (resExt k A) (resExt k B) f g := by
  induction n generalizing X U with
  | zero =>
    obtain ⟨m,hm,hq,hj⟩ := a
    exact ⟨m,fun a => hm (k a),hq,hj⟩
  | succ n ih =>
    obtain ⟨b,⟨m,hm,hq,hj⟩,t⟩ := a
    exact ⟨b,⟨m,fun a => hm (k a),hq,hj⟩,ih t⟩

theorem projective_splice {A : Extension n X Y} {B : Extension m Y Z}
    (a : allProj A) (b : allProj B) : allProj (splice B A) := by
  induction n generalizing X with
  | zero => exact ⟨a,b⟩
  | succ n ih => exact ⟨a.1,ih a.2⟩

theorem tensor_splice (U : Lat R G) (A : Extension n X Y) (B : Extension m Y Z) :
    tensorExt U (splice B A) = splice (tensorExt U B) (tensorExt U A) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [splice,tensorExt,ih]

theorem tensor_res (U : Lat R G) (A : Extension n X Y) (k : K →* G) :
    resExt k (tensorExt U A) = tensorExt (resLat U k) (resExt k A) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [resExt,tensorExt,ih]; rfl

variable [Fintype G]

theorem projective_tensor_ext (U : Lat R G) {A : Extension n X Y} (a : allProj A) :
    allProj (tensorExt U A) := by
  induction n generalizing X with
  | zero => exact tensor_projective A.M U a
  | succ n ih => exact ⟨tensor_projective A.2.1.M U a.1,ih a.2⟩

theorem extension_lift (A : Extension n X Y) (B : Extension n U V)
    (h : allProj A) {f : X.V →ₗ[R] U.V} (hf : intertwines X U f) : ∃ g, links A B f g := by
  induction n generalizing X U with
  | zero => exact sq_lift A B h hf
  | succ n ih =>
    obtain ⟨b,hb⟩ := sq_lift A.2.1 B.2.1 h.1 hf
    obtain ⟨g,hg⟩ := ih A.2.2 B.2.2 h.2 (sq_eqv hb)
    exact ⟨g,b,hb,hg⟩

theorem extension_unique {A : Extension n X Y} {B : Extension n U V} (h : allProj A)
    {f f' : X.V →ₗ[R] U.V} {g g' : Y.V →ₗ[R] V.V}
    (a : links A B f g) (b : links A B f' g') (hf : through X U (f-f')) :
    through Y V (g-g') := by
  induction n generalizing X U with
  | zero => exact sq_unique h a b hf
  | succ n ih =>
    obtain ⟨_,u,v⟩ := a
    obtain ⟨_,w,z⟩ := b
    exact ih h.2 v z (sq_unique h.1 u w hf)

theorem extension_agree {A : Extension n X Y} {B : Extension n U V} (h : allProj A)
    {f : X.V →ₗ[R] U.V} {g g' : Y.V →ₗ[R] V.V}
    (a : links A B f g) (b : links A B f g') : through Y V (g-g') := by
  apply extension_unique h a b
  have hh : ∃ P : Lat R G, latProj P := by
    cases n with
    | zero => exact ⟨_,h⟩
    | succ n => exact ⟨_,h.1⟩
  obtain ⟨P,hp⟩ := hh
  exact ⟨P,0,0,hp,fun _ _ => by simp,fun _ _ => by simp,fun _ => by simp⟩

end PrimeOrder
