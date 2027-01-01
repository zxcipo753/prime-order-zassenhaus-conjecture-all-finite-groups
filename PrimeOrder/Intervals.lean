module
public import PrimeOrder.FrameBasis

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R G K : Type} [CommRing R] [Group G] [Group K] {n : ℕ}

structure Graded (U : Lat R G) (N : ℕ) where
  V : ℕ → Submodule R U.V
  D : Module.End R U.V
  act : ∀ m g x, x ∈ V m → U.ρ g x ∈ V m
  eqD : intertwines U U D
  low : ∀ m x, x ∈ V (m+1) → D x ∈ V m
  square : ∀ x, D (D x) = 0
  exactAt : ∀ m < N, ∀ x ∈ V m, D x = 0 → ∃ y ∈ V (m+1), D y = x

variable {U X Y : Lat R G} {N : ℕ} (B : Graded U N)

abbrev memberAt (m : ℕ) (x : U.V) := x ∈ B.V m

structure cycleID (m : ℕ) (f : X.V →ₗ[R] U.V) : Prop where
  eqv : intertwines X U f
  mono : Function.Injective f
  image : ∀ x, (x ∈ B.V m ∧ B.D x = 0) ↔ ∃ a, f a = x

variable [IsDomain R] [IsPrincipalIdealRing R]

abbrev cycleSpace (m : ℕ) := B.V m ⊓ B.D.ker

abbrev cycleLat (m : ℕ) : Lat R G :=
  ⟨cycleSpace B m,U.ρ.subrepresentation _ (by
    intro g x hx
    exact ⟨B.act m g x hx.1,show B.D (U.ρ g x) = 0 by
      rw [B.eqD,show B.D x = 0 from hx.2,map_zero]⟩)⟩

theorem cycle_inclusion (m : ℕ) :
    cycleID (X := cycleLat B m) B m (cycleSpace B m).subtype :=
  ⟨fun _ _ => rfl,Subtype.val_injective,fun _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩⟩

theorem cut_step {l : ℕ} (hl : l < N)
    {i : X.V →ₗ[R] U.V} {j : Y.V →ₗ[R] U.V}
    (hi : cycleID (X := X) B l i) (hj : cycleID (X := Y) B (l+1) j) :
    ∃ A : SES X Y, segment U B.D (memberAt (U := U) B) l A i j ∧
      ∀ (K : Type) [Group K] (k : K →* G) (W Z : Lat R K) (E : SES W Z)
        (f : W.V →ₗ[R] X.V) (v : Z.V →ₗ[R] U.V),
        segment (resLat U k) B.D (memberAt (U := U) B) l E (i.comp f) v →
        ∃ g, j.comp g = v ∧ sq E (resSES A k) f g := by
  let M : Lat R G := ⟨B.V (l+1),U.ρ.subrepresentation _ (fun g x => B.act _ g x)⟩
  let π := (B.V (l+1)).subtype
  let e := LinearEquiv.ofInjective i hi.mono
  let q : M.V →ₗ[R] X.V := e.symm.toLinearMap.comp ((B.D.comp π).codRestrict i.range
    fun x => (hi.image _).mp ⟨B.low l _ x.property,B.square _⟩)
  have eq (x : M.V) : i (q x) = B.D x.val := LinearEquiv.ofInjective_symm_apply _ (h := hi.mono)
    ((B.D.comp π).codRestrict i.range (fun x => (hi.image _).mp ⟨B.low l _ x.property,B.square _⟩) x)
  have hz (y) := (hj.image (j y)).mpr ⟨y,rfl⟩
  let t : Y.V →ₗ[R] M.V := j.codRestrict _ fun y => (hz y).1
  have ht : intertwines Y M t := fun g y => Subtype.ext (hj.eqv g y)
  have hq : intertwines M X q := by
    intro g x
    apply hi.mono
    rw [eq,hi.eqv,eq]
    exact B.eqD g x.val
  have onto : Function.Surjective q := by
    intro x
    have h := (hi.image (i x)).mpr ⟨x,rfl⟩
    obtain ⟨y,hy,he⟩ := B.exactAt l hl _ h.1 h.2
    exact ⟨⟨y,hy⟩,hi.mono ((eq _).trans he)⟩
  have ex (x : M.V) : q x = 0 ↔ ∃ y, t y = x := by
    constructor
    · intro h
      obtain ⟨y,hy⟩ := (hj.image x.val).mp ⟨x.property,by rw [← eq,h,map_zero]⟩
      exact ⟨y,Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      apply hi.mono
      rw [eq,map_zero]
      exact (hz y).2
  let A : SES X Y := ⟨M,q,t,hq,ht,onto,fun _ _ h => hj.mono (congrArg Subtype.val h),ex⟩
  refine ⟨A,⟨π,fun _ _ => rfl,fun x => x.property,fun x => (eq x).symm,fun _ => rfl⟩,?_⟩
  rintro K _ k W Z E f v ⟨m,hm,hp,hd,hj'⟩
  let b := m.codRestrict (B.V (l+1)) hp
  have hb (x) : q (b x) = f (E.q x) := hi.mono ((eq _).trans (hd x))
  obtain ⟨s,r,_,_,hr⟩ := ses_split A
  let g := r.comp (b.comp E.j)
  have hg (z) : b (E.j z) = t (g z) := by
    have h := hr (b (E.j z))
    change t (r _) = _ - s (q (b (E.j z))) at h
    rw [hb,ses_zero,map_zero,map_zero,sub_zero] at h
    exact h.symm
  refine ⟨g,LinearMap.ext (fun z => ?_),b,fun a x => Subtype.ext (hm a x),hb,hg⟩
  exact (congrArg Subtype.val (hg z)).symm.trans (hj' z)

theorem cut_interval {l : ℕ} (hl : l+n+1 ≤ N)
    {i : X.V →ₗ[R] U.V} {j : Y.V →ₗ[R] U.V}
    (hi : cycleID (X := X) B l i) (hj : cycleID (X := Y) B (l+n+1) j) :
    ∃ A : Extension n X Y, route U B.D (memberAt B) l A i j ∧
      ∀ (K : Type) [Group K] (k : K →* G) (W Z : Lat R K) (E : Extension n W Z)
        (f : W.V →ₗ[R] X.V) (g : Z.V →ₗ[R] Y.V),
        route (resLat U k) B.D (memberAt (U := U) B) l E (i.comp f) (j.comp g) →
        links E (resExt k A) f g := by
  induction n generalizing X l with
  | zero =>
    obtain ⟨A,hA,h⟩ := cut_step B hl hi hj
    refine ⟨A,hA,?_⟩
    intro K _ k W Z E f g e
    obtain ⟨b,hb,he⟩ := h K k W Z E f _ e
    have eq : b = g := LinearMap.ext (fun x => hj.mono (DFunLike.congr_fun hb x))
    subst b
    exact he
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := cut_step B (show l < N by omega) hi (cycle_inclusion B (l+1))
    rw [show l+(n+1)+1 = l+1+n+1 by omega] at hj
    obtain ⟨C,hC,hc⟩ := ih (l := l+1) (by omega) (cycle_inclusion B (l+1)) hj
    refine ⟨⟨_,A,C⟩,⟨_,hA,hC⟩,?_⟩
    rintro K _ k W Z E f g ⟨b,hb,h⟩
    obtain ⟨v,hv,e⟩ := ha K k W _ E.2.1 f b hb
    subst b
    exact ⟨v,e,hc K k _ Z E.2.2 v g h⟩

end PrimeOrder
