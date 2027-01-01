module
public import PrimeOrder.Extensions

@[expose] public section
noncomputable section
open LinearMap
namespace PrimeOrder

variable {R G : Type} [CommRing R] [Group G] {X Y U V W : Lat R G} {n : ℕ}

def crossed (X Y : Lat R G) (d : G → X.V →ₗ[R] Y.V) : Prop :=
  (∀ x, d 1 x = 0) ∧ ∀ g h x, d (g*h) x = d g (X.ρ h x) + Y.ρ g (d h x)

theorem coordinates (A : SES X Y) :
    ∃ (d : G → X.V →ₗ[R] Y.V) (s : X.V →ₗ[R] A.M.V),
      crossed X Y d ∧ (∀ x, A.q (s x) = x) ∧
      ∀ g x, A.j (d g x) = A.M.ρ g (s x) - s (X.ρ g x) := by
  obtain ⟨s,r,hs,_,hr⟩ := ses_split A
  let d (g : G) := r.comp ((A.M.ρ g).comp s)
  have hd (g x) : A.j (d g x) = A.M.ρ g (s x) - s (X.ρ g x) := by
    unfold d
    rw [comp_apply,comp_apply,hr,A.eqQ,hs]
  refine ⟨d,s,⟨fun x => A.mono ?_,fun g h x => A.mono ?_⟩,hs,hd⟩
  · rw [hd,map_one,map_one,Module.End.one_apply,Module.End.one_apply,sub_self,map_zero]
  · rw [hd,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,map_add,A.eqJ,
      hd,hd,map_sub]
    abel

abbrev twistSES {d : G → X.V →ₗ[R] Y.V} (h : crossed X Y d) : SES X Y where
  M := ⟨X.V × Y.V,
    { toFun g := ((X.ρ g).comp (fst R X.V Y.V)).prod
        ((d g).comp (fst R X.V Y.V) + (Y.ρ g).comp (snd R X.V Y.V))
      map_one' := by
        apply LinearMap.ext
        rintro ⟨x,y⟩
        change (X.ρ 1 x,d 1 x + Y.ρ 1 y) = (x,y)
        rw [h.1,map_one,map_one,Module.End.one_apply,Module.End.one_apply,zero_add]
      map_mul' g k := by
        apply LinearMap.ext
        rintro ⟨x,y⟩
        change (X.ρ (g*k) x,d (g*k) x + Y.ρ (g*k) y) =
          (X.ρ g (X.ρ k x),d g (X.ρ k x) + Y.ρ g (d k x + Y.ρ k y))
        rw [h.2,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,map_add,add_assoc] }⟩
  q := fst R _ _
  j := inr R _ _
  eqQ _ _ := rfl
  eqJ g y := by
    change (0,Y.ρ g y) = (X.ρ g 0,d g 0 + Y.ρ g y)
    rw [map_zero,map_zero,zero_add]
  onto x := ⟨(x,0),rfl⟩
  mono _ _ h := congrArg Prod.snd h
  ex z := by
    rcases z with ⟨x,y⟩
    change x = 0 ↔ ∃ t, ((0 : X.V),t) = (x,y)
    simp [eq_comm]

theorem ses_pair (A : SES X Y) (B : SES U V) {f : W.V →ₗ[R] X.V} {g : W.V →ₗ[R] U.V}
    (hf : intertwines W X f) (hg : intertwines W U g) :
    ∃ C : SES W (pairLat Y V), sq C A f (fst R _ _) ∧ sq C B g (snd R _ _) := by
  obtain ⟨a,s,ha,hs,ea⟩ := coordinates A
  obtain ⟨b,t,hb,ht,eb⟩ := coordinates B
  let d (k : G) := ((a k).comp f).prod ((b k).comp g)
  have hd : crossed W (pairLat Y V) d := by
    constructor
    · intro x
      change (a 1 (f x),b 1 (g x)) = (0,0)
      rw [ha.1,hb.1]
    · intro k l x
      change (a (k*l) (f x),b (k*l) (g x)) =
        (a k (f (W.ρ l x)) + Y.ρ k (a l (f x)),b k (g (W.ρ l x)) + V.ρ k (b l (g x)))
      rw [ha.2,hb.2,hf,hg]
  let i := fst R W.V (Y.V × V.V)
  let j := snd R W.V (Y.V × V.V)
  refine ⟨twistSES hd,⟨s.comp (f.comp i) + A.j.comp ((fst R _ _).comp j),?_,?_,?_⟩,
    ⟨t.comp (g.comp i) + B.j.comp ((snd R _ _).comp j),?_,?_,?_⟩⟩
  · rintro k ⟨x,y,z⟩
    change s (f (W.ρ k x)) + A.j (a k (f x) + Y.ρ k y) = A.M.ρ k (s (f x) + A.j y)
    rw [hf,map_add,ea,A.eqJ,map_add]; abel
  · rintro ⟨x,y,z⟩
    change A.q (s (f x) + A.j y) = f x
    rw [map_add,hs,ses_zero,add_zero]
  · rintro ⟨y,z⟩
    change s (f 0) + A.j y = A.j y
    rw [map_zero,map_zero,zero_add]
  · rintro k ⟨x,y,z⟩
    change t (g (W.ρ k x)) + B.j (b k (g x) + V.ρ k z) = B.M.ρ k (t (g x) + B.j z)
    rw [hg,map_add,eb,B.eqJ,map_add]; abel
  · rintro ⟨x,y,z⟩
    change B.q (t (g x) + B.j z) = g x
    rw [map_add,ht,ses_zero,add_zero]
  · rintro ⟨y,z⟩
    change t (g 0) + B.j z = B.j z
    rw [map_zero,map_zero,zero_add]

theorem ses_push (A : SES X Y) {f : Y.V →ₗ[R] V.V} (hf : intertwines Y V f) :
    ∃ C : SES X V, sq A C LinearMap.id f := by
  obtain ⟨a,s,ha,hs,ea⟩ := coordinates A
  obtain ⟨t,r,_,hr,er⟩ := ses_split A
  let u := r.comp (LinearMap.id - s.comp A.q)
  have eu (z) : A.j (u z) = z - s (A.q z) := by
    change A.j (r (z - s (A.q z))) = _
    rw [er,map_sub,hs,sub_self,map_zero,sub_zero]
  have hu (k z) : u (A.M.ρ k z) = a k (A.q z) + Y.ρ k (u z) := by
    apply A.mono
    rw [eu,A.eqQ,map_add,ea,A.eqJ,eu,map_sub]; abel
  let d (k : G) := f.comp (a k)
  have hd : crossed X V d := by
    constructor
    · intro x; rw [show d 1 x = f (a 1 x) from rfl,ha.1,map_zero]
    · intro k l x
      simp only [d,comp_apply,ha.2,map_add,hf _ _]
  refine ⟨twistSES hd,A.q.prod (f.comp u),?_,fun _ => rfl,fun y => ?_⟩
  · intro k z
    change (A.q (A.M.ρ k z),f (u (A.M.ρ k z))) =
      (X.ρ k (A.q z),f (a k (A.q z)) + V.ρ k (f (u z)))
    rw [hu,A.eqQ,map_add,hf]
  · change (A.q (A.j y),f (r (A.j y - s (A.q (A.j y))))) = (0,f y)
    rw [ses_zero,map_zero,sub_zero,hr]

theorem extension_pair (A : Extension n X Y) (B : Extension n U V)
    {f : W.V →ₗ[R] X.V} {g : W.V →ₗ[R] U.V}
    (hf : intertwines W X f) (hg : intertwines W U g) :
    ∃ C : Extension n W (pairLat Y V), links C A f (fst R _ _) ∧ links C B g (snd R _ _) := by
  induction n generalizing X U W with
  | zero => exact ses_pair A B hf hg
  | succ n ih =>
    obtain ⟨M,h,k⟩ := ses_pair A.2.1 B.2.1 hf hg
    obtain ⟨C,a,b⟩ := ih A.2.2 B.2.2 (sq_eqv h) (sq_eqv k)
    exact ⟨⟨_,M,C⟩,⟨_,h,a⟩,⟨_,k,b⟩⟩

theorem extension_push (A : Extension n X Y) {f : Y.V →ₗ[R] V.V} (hf : intertwines Y V f) :
    ∃ C : Extension n X V, links A C LinearMap.id f := by
  induction n generalizing X with
  | zero => exact ses_push A hf
  | succ n ih =>
    obtain ⟨C,h⟩ := ih A.2.2
    exact ⟨⟨_,A.2.1,C⟩,LinearMap.id,
      ⟨LinearMap.id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩,h⟩

theorem baer_difference (A B : Extension n X Y) :
    ∃ (C : Extension n X (pairLat Y Y)) (D : Extension n X Y),
      links C A LinearMap.id (fst R _ _) ∧ links C B LinearMap.id (snd R _ _) ∧
      links C D LinearMap.id (fst R _ _ - snd R _ _) := by
  have hi : intertwines X X LinearMap.id := fun _ _ => rfl
  obtain ⟨C,h,k⟩ := extension_pair A B hi hi
  have hu : intertwines (pairLat Y Y) Y (fst R _ _ - snd R _ _) := by
    intro a z
    exact (map_sub (Y.ρ a) z.1 z.2).symm
  obtain ⟨D,l⟩ := extension_push C hu
  exact ⟨C,D,h,k,l⟩

end PrimeOrder
