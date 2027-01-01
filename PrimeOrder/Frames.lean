module
public import PrimeOrder.Routes

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R G : Type} [CommRing R] [Group G] {X Y U : Lat R G}
    {n : ℕ}

structure Frame (X : Lat R G) (n : ℕ) where
  U : Lat R G
  C : Type
  [fc : Fintype C]
  d : C → ℕ
  bd : ∀ c, d c ≤ n
  coord : U.V ≃ₗ[R] (C → R)
  P : ℕ → U.V → Prop
  grade : ∀ m v, P m v ↔ supported d m (coord v)
  D : Module.End R U.V
  S : Module.End R U.V
  i : X.V →ₗ[R] U.V
  z : R →ₗ[R] U.V
  r : U.V →ₗ[R] R
  bottom : ∀ x, P 0 (i x)
  shape : ∀ v, P 0 v → ∃ x, i x = v
  inj : Function.Injective i
  top : ∀ b, P n (z b)
  rz : ∀ b, r (z b) = b
  eqi : intertwines X U i
  eqz : intertwines (line R G) U z
  eqd : intertwines U U D
  sqr : ∀ v, D (D v) = 0
  lower : ∀ m x, P m x → ∀ c, coord (D x) c ≠ 0 → m = d c + 1
  raise : ∀ m x, P m x → P (m+1) (S x)
  act : ∀ m x, P m x → ∀ g, P m (U.ρ g x)
  botCycle : ∀ x, D (i x) = 0
  topCycle : ∀ b, D (z b) = 0
  hom : ∀ v, D (S v) + S (D v) = v - z (r v)

attribute [instance] Frame.fc

theorem frame_zero (F : Frame X n) (m) : F.P m 0 := by
  rw [F.grade,map_zero]
  exact fun _ h => (h rfl).elim

def initialFrame (R G : Type) [CommRing R] [Group G] : Frame (line R G) 0 where
  U := line R G
  C := Unit
  d := fun _ => 0
  bd := fun _ => le_rfl
  coord := { toFun := fun b _ => b
             invFun := fun f => f ()
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }
  P := fun n b => b ≠ 0 → 0 = n
  grade := fun _ _ => ⟨fun h _ => h,fun h => h ()⟩
  D := 0
  S := 0
  i := LinearMap.id
  z := LinearMap.id
  r := LinearMap.id
  bottom := fun _ _ => rfl
  shape := fun x _ => ⟨x,rfl⟩
  inj := Function.injective_id
  top := fun _ _ => rfl
  rz := fun _ => rfl
  eqi := fun _ _ => rfl
  eqz := fun _ _ => rfl
  eqd := fun _ _ => rfl
  sqr := fun _ => rfl
  lower := fun _ _ _ _ h => (h rfl).elim
  raise := fun _ _ _ h => (h rfl).elim
  act := fun _ _ h _ => h
  botCycle := fun _ => rfl
  topCycle := fun _ => rfl
  hom := by intro v; simp

def prependCoords {J C : Type} (b : X.V ≃ₗ[R] (J → R)) (e : U.V ≃ₗ[R] (C → R)) :
    (X.V × X.V × U.V) ≃ₗ[R] (J ⊕ J ⊕ C → R) where
  toFun w := Sum.elim (b w.1) (Sum.elim (b w.2.1) (e w.2.2))
  invFun f := (b.symm (fun j => f (.inl j)),b.symm (fun j => f (.inr (.inl j))),
    e.symm (fun c => f (.inr (.inr c))))
  map_add' := by
    intro x y
    funext c
    rcases c with j|j|i <;> simp
  map_smul' := by
    intro r x
    funext c
    rcases c with j|j|i <;> simp
  left_inv := by intro x; simp
  right_inv := by
    intro f
    funext c
    rcases c with j|j|i <;> simp

theorem prepend_frame (F : Frame Y n) (A : SES X Y) :
    ∃ (L : Frame X (n+1)) (u : F.U.V →ₗ[R] L.U.V),
      segment L.U L.D L.P 0 A L.i (u.comp F.i) ∧
      u.comp F.z = L.z ∧ (∀ m x, F.P m x → L.P (1+m) (u x)) ∧
      (∀ v, L.D (u v) = u (F.D v)) ∧ intertwines F.U L.U u := by
  obtain ⟨s,r,hs,hr,he⟩ := ses_split A
  let f (g : G) := F.i.comp (r.comp ((A.M.ρ g).comp s))
  have hf (g x) : A.j (r (A.M.ρ g (s x))) = A.M.ρ g (s x) - s (X.ρ g x) := by
    rw [he,A.eqQ,hs]
  have hc : crossed X F.U f := by
    constructor
    · intro x
      have e : r (s x) = 0 := A.mono (by rw [he,hs,sub_self,map_zero])
      simp [f,e]
    · intro a b x
      simp only [f,LinearMap.comp_apply]
      rw [← F.eqi,← map_add]
      congr 1
      apply A.mono
      rw [hf,map_add,hf,A.eqJ,hf,map_sub,map_mul,map_mul,Module.End.mul_apply,
        Module.End.mul_apply]
      abel
  let L := pairLat X (twistSES hc).M
  let B := Module.Free.chooseBasis R X.V
  let b := B.equivFun
  let J := Module.Free.ChooseBasisIndex R X.V
  let d : J ⊕ J ⊕ F.C → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun c => F.d c + 1))
  let P (m : ℕ) (v : X.V × X.V × F.U.V) :=
    (m ≠ 0 → v.1 = 0) ∧ (m ≠ 1 → v.2.1 = 0) ∧
      (m = 0 → v.2.2 = 0) ∧ F.P (m-1) v.2.2
  let u : F.U.V →ₗ[R] L.V := (inr R _ _).comp (inr R _ _)
  let i : X.V →ₗ[R] L.V := inl R _ _
  let π : L.V →ₗ[R] F.U.V := (snd R _ _).comp (snd R _ _)
  let D : Module.End R L.V := (i.comp ((fst R _ _).comp (snd R _ _))) + u.comp (F.D.comp π)
  let S : Module.End R L.V :=
    ((inr R _ _).comp ((inl R _ _).comp (fst R _ _))) + u.comp (F.S.comp π)
  have hd (x y z) : D (x,y,z) = (y,0,F.D z) := by
    change ((y,0,0) : X.V × X.V × F.U.V) + (0,0,F.D z) = _
    simp
  have ht (x y z) : S (x,y,z) = (0,x,F.S z) := by
    change ((0,x,0) : X.V × X.V × F.U.V) + (0,0,F.S z) = _
    simp
  have act (g x y z) : L.ρ g (x,y,z) = (X.ρ g x,X.ρ g y,f g y + F.U.ρ g z) := rfl
  have hu : intertwines F.U L u := by
    intro g x
    change (0,0,F.U.ρ g x) = L.ρ g (0,0,x)
    rw [act,map_zero,map_zero,zero_add]
  have hi : intertwines X L i := by
    intro g x
    change (X.ρ g x,0,0) = L.ρ g (x,0,0)
    rw [act,map_zero,map_zero,map_zero,zero_add]
  have hp (m x) (hx : F.P m x) : P (1+m) (u x) := by
    refine ⟨fun _ => rfl,fun _ => rfl,by omega,?_⟩
    rwa [show 1+m-1=m by omega]
  have hd' (v) : D (u v) = u (F.D v) := hd 0 0 v
  refine ⟨⟨L,J ⊕ J ⊕ F.C,d,?_,prependCoords (X := X) (U := F.U) b F.coord,
    P,?_,D,S,i,u.comp F.z,F.r.comp π,?_,?_,?_,?_,F.rz,hi,eqv_comp hu F.eqz,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,u,?_,rfl,hp,hd',hu⟩
  · rintro (j|j|c)
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (F.bd c)
  · rintro m ⟨x,y,v⟩
    constructor
    · rintro ⟨hx,hy,hv,h⟩ (j|j|c) hne
      · by_contra h'
        exact hne (by change b x j = 0; rw [show x = 0 from hx (Ne.symm h'),map_zero];rfl)
      · by_contra h'
        exact hne (by change b y j = 0; rw [show y = 0 from hy (Ne.symm h'),map_zero];rfl)
      · change F.coord v c ≠ 0 at hne
        have h0 : m ≠ 0 := fun e => hne (by rw [show v = 0 from hv e,map_zero];rfl)
        have hh := (F.grade _ _).mp h c hne
        change F.d c + 1 = m
        omega
    · intro h
      have h0 (hm : m = 0) : v = 0 := by
        apply F.coord.injective
        rw [map_zero]
        funext c
        by_contra hn
        have eh : F.d c + 1 = m := h (.inr (.inr c)) hn
        omega
      refine ⟨fun hm => ?_,fun hm => ?_,h0,(F.grade _ _).mpr (fun c hc' => ?_)⟩
      · apply b.injective
        rw [map_zero]
        funext j
        by_contra he'
        exact hm (h (.inl j) he').symm
      · apply b.injective
        rw [map_zero]
        funext j
        by_contra he'
        exact hm (h (.inr (.inl j)) he').symm
      · have eh : F.d c + 1 = m := h (.inr (.inr c)) hc'
        omega
  · exact fun x => ⟨fun h => (h rfl).elim,fun _ => rfl,fun _ => rfl,frame_zero F _⟩
  · rintro ⟨x,y,v⟩ ⟨_,hy,hv,_⟩
    exact ⟨x,Prod.ext rfl (Prod.ext (hy (by decide)).symm (hv rfl).symm)⟩
  · exact fun _ _ e => congrArg Prod.fst e
  · intro t
    rw [Nat.add_comm n 1]
    exact hp _ _ (F.top t)
  · rintro g ⟨x,y,v⟩
    rw [act,hd,hd,act,map_zero,map_zero,zero_add,map_add,F.eqd]
    simp only [f,LinearMap.comp_apply,F.botCycle,zero_add]
  · rintro ⟨x,y,v⟩
    rw [hd,hd,F.sqr];rfl
  · rintro m ⟨x,y,v⟩ ⟨_,hy,hv,h⟩ (j|j|c) hn
    · rw [hd] at hn
      by_contra hh
      apply hn
      change b y j = 0
      rw [show y = 0 from hy hh,map_zero];rfl
    · rw [hd] at hn
      exact (hn (by change b 0 j = 0; rw [map_zero];rfl)).elim
    · rw [hd] at hn
      have := F.lower _ _ h c hn
      change m = F.d c + 1 + 1
      omega
  · rintro m ⟨x,y,v⟩ ⟨hx,_,hv,h⟩
    rw [ht]
    refine ⟨fun _ => rfl,fun he' => hx (by omega),by omega,?_⟩
    change F.P (m+1-1) (F.S v)
    by_cases hm : m = 0
    · rw [show v = 0 from hv hm,map_zero];exact frame_zero _ _
    rw [show m+1-1=m-1+1 by omega]
    exact F.raise _ _ h
  · rintro m ⟨x,y,v⟩ ⟨hx,hy,hv,h⟩ g
    rw [act]
    refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,?_⟩
    · change X.ρ g x = 0
      rw [show x = 0 from hx e,map_zero]
    · change X.ρ g y = 0
      rw [show y = 0 from hy e,map_zero]
    · change f g y + F.U.ρ g v = 0
      rw [show y = 0 from hy (by omega),show v = 0 from hv e,map_zero,map_zero,zero_add]
    · change F.P (m-1) (f g y + F.U.ρ g v)
      by_cases hm : m = 1
      · subst m
        obtain ⟨w,hw⟩ := F.shape v h
        rw [← hw,← F.eqi]
        exact (show F.P 0 (F.i (r (A.M.ρ g (s y))) + F.i (Y.ρ g w)) from
          by rw [← map_add];exact F.bottom _)
      rw [show y = 0 from hy hm,map_zero,zero_add]
      exact F.act _ _ h g
  · intro x
    change D (x,0,0) = 0
    rw [hd,map_zero];rfl
  · intro x
    rw [LinearMap.comp_apply,hd',F.topCycle,map_zero]
  · rintro ⟨x,y,v⟩
    rw [ht,hd,hd,ht]
    exact Prod.ext (show x + 0 = x - 0 by simp) (Prod.ext (show 0 + y = y - 0 by simp) (F.hom v))
  · let m : A.M.V →ₗ[R] L.V := (inr R _ _).comp (A.q.prod (F.i.comp r))
    refine ⟨m,?_,fun v => ⟨fun _ => rfl,fun h => (h rfl).elim,by omega,F.bottom _⟩,?_,?_⟩
    · intro g v
      change (0,A.q (A.M.ρ g v),F.i (r (A.M.ρ g v))) = L.ρ g (0,A.q v,F.i (r v))
      rw [act,map_zero,A.eqQ,← F.eqi]
      simp only [f,LinearMap.comp_apply,← map_add]
      congr 3
      apply A.mono
      rw [map_add,hf,A.eqJ,he,he,A.eqQ,map_sub];abel
    · intro v
      change D (0,A.q v,F.i (r v)) = (A.q v,0,0)
      rw [hd,F.botCycle]
    · intro v
      change (0,A.q (A.j v),F.i (r (A.j v))) = (0,0,F.i v)
      rw [ses_zero,hr]

end PrimeOrder
