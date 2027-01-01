module
public import PrimeOrder.Primitive

@[expose] public section
noncomputable section
open LinearMap Finset
open scoped Classical
namespace PrimeOrder

variable {p : ℕ} [Fact p.Prime] {G K T : Type} [Group G] [Group K] [CommGroup T]
    {X Y M N P : Lat ℤ_[p] G} {Q : Subgroup G}

abbrev nullLat (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Lat ℤ_[p] G :=
  ⟨Fin 0 → ℤ_[p],Representation.trivial ℤ_[p] G _⟩

theorem selected_sum (hX : selectedComponents X Q) (hY : selectedComponents Y Q) :
    selectedComponents (pairLat X Y) Q := by
  obtain ⟨I,_,A,i,hi,ha,hp,r,hr,er,hx⟩ := hX
  obtain ⟨J,_,B,j,hj,hb,hq,s,hs,es,hy⟩ := hY
  let D : I ⊕ J → Lat ℤ_[p] G := Sum.elim A B
  let F : ∀ t, (D t).V →ₗ[ℤ_[p]] (pairLat X Y).V
    | .inl a => (inl ℤ_[p] _ _).comp (i a)
    | .inr b => (inr ℤ_[p] _ _).comp (j b)
  refine ⟨I ⊕ J,inferInstance,D,F,?_,?_,?_,?_⟩
  · rintro (a|b) g x
    · change (i a ((A a).ρ g x),0) = (X.ρ g (i a x),Y.ρ g 0)
      exact Prod.ext (hi a g x) (map_zero _).symm
    · change (0,j b ((B b).ρ g x)) = (X.ρ g 0,Y.ρ g (j b x))
      exact Prod.ext (map_zero _).symm (hj b g x)
  · rintro (a|b)
    · exact ha a
    · exact hb b
  · rintro (a|b)
    · exact hp a
    · exact hq b
  · let w : ∀ a, (pairLat X Y).V →ₗ[ℤ_[p]] (D a).V
      | .inl a => (r a).comp (fst ℤ_[p] _ _)
      | .inr b => (s b).comp (snd ℤ_[p] _ _)
    refine ⟨w,?_,?_,?_⟩
    · rintro (a|b) g z
      · exact hr a g z.1
      · exact hs b g z.2
    · rintro (a|b) z
      · exact er a z
      · exact es b z
    rintro ⟨x,y⟩
    rw [Fintype.sum_sum_type]
    change ∑ a, inl ℤ_[p] X.V Y.V (i a (r a x)) + ∑ b, inr ℤ_[p] X.V Y.V (j b (s b y)) = _
    rw [← map_sum,← map_sum,hx,hy]
    simp

theorem proj_pair (h : latProj X) (k : latProj Y) : latProj (pairLat X Y) := by
  let i : X.ρ.asModule × Y.ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] G] (pairLat X Y).ρ.asModule :=
    (groupMap (X := X) (Y := pairLat X Y) (f := inl ℤ_[p] _ _) (fun g x => by
      change (X.ρ g x,0) = (X.ρ g x,Y.ρ g 0); rw [map_zero])).coprod
    (groupMap (X := Y) (Y := pairLat X Y) (f := inr ℤ_[p] _ _) (fun g y => by
      change (0,Y.ρ g y) = (X.ρ g 0,Y.ρ g y); rw [map_zero]))
  let j := (groupMap (X := pairLat X Y) (Y := X) (f := fst ℤ_[p] _ _) (fun _ _ => rfl)).prod
    (groupMap (X := pairLat X Y) (Y := Y) (f := snd ℤ_[p] _ _) (fun _ _ => rfl))
  unfold latProj at *
  apply Module.Projective.of_split j i
  apply LinearMap.ext
  intro x
  change (x.1,(0 : Y.V)) + ((0 : X.V),x.2) = (x.1,x.2)
  simp

theorem proj_retract (h : latProj X) (i : Y.V →ₗ[ℤ_[p]] X.V) (j : X.V →ₗ[ℤ_[p]] Y.V)
    (hi : intertwines Y X i) (hj : intertwines X Y j) (he : ∀ x, j (i x) = x) :
    latProj Y := by
  unfold latProj at *
  exact Module.Projective.of_split (groupMap hi) (groupMap hj) (LinearMap.ext he)

theorem proj_pieces (k : K →* G) (e : M.V ≃ₗ[ℤ_[p]] X.V × Y.V)
    (he : intertwines M (pairLat X Y) e.toLinearMap)
    (hp : latProj (resLat M k)) : latProj (resLat X k) ∧ latProj (resLat Y k) := by
  have hh (a : G) (x : X.V) (y : Y.V) :
      e.symm (X.ρ a x,Y.ρ a y) = M.ρ a (e.symm (x,y)) := by
    apply e.injective
    have h := he a (e.symm (x,y))
    rw [LinearEquiv.coe_coe,e.apply_symm_apply] at h
    rw [e.apply_symm_apply,h]
    rfl
  constructor
  · apply proj_retract hp (e.symm.toLinearMap.comp (inl ℤ_[p] _ _))
      ((fst ℤ_[p] _ _).comp e.toLinearMap)
    · intro a x
      change e.symm (X.ρ (k a) x,0) = M.ρ (k a) (e.symm (x,0))
      simpa only [map_zero] using hh (k a) x 0
    · exact fun a x => congrArg Prod.fst (he (k a) x)
    · intro x
      change (e (e.symm (x,0))).1 = x
      rw [e.apply_symm_apply]
  · apply proj_retract hp (e.symm.toLinearMap.comp (inr ℤ_[p] _ _))
      ((snd ℤ_[p] _ _).comp e.toLinearMap)
    · intro a y
      change e.symm (0,Y.ρ (k a) y) = M.ρ (k a) (e.symm (0,y))
      simpa only [map_zero] using hh (k a) 0 y
    · exact fun a y => congrArg Prod.snd (he (k a) y)
    · intro y
      change (e (e.symm (0,y))).2 = y
      rw [e.apply_symm_apply]

theorem split_smaller (M : Lat ℤ_[p] G) (h : ¬indecomposable M.ρ) :
    ∃ (X Y : Lat ℤ_[p] G) (e : M.V ≃ₗ[ℤ_[p]] X.V × Y.V),
      intertwines M (pairLat X Y) e.toLinearMap ∧
      Module.finrank ℤ_[p] X.V < Module.finrank ℤ_[p] M.V ∧
      Module.finrank ℤ_[p] Y.V < Module.finrank ℤ_[p] M.V := by
  unfold indecomposable at h
  push Not at h
  obtain ⟨U,V,hc,hu,hv,hU,hV⟩ := h
  let X : Lat ℤ_[p] G := ⟨U,M.ρ.subrepresentation U hu⟩
  let Y : Lat ℤ_[p] G := ⟨V,M.ρ.subrepresentation V hv⟩
  let e := Submodule.prodEquivOfIsCompl U V hc
  obtain ⟨u,eu,nu⟩ := U.ne_bot_iff.mp hU
  obtain ⟨v,ev,nv⟩ := V.ne_bot_iff.mp hV
  have : Nontrivial U := ⟨⟨⟨u,eu⟩,0,fun h => nu (congrArg Subtype.val h)⟩⟩
  have : Nontrivial V := ⟨⟨⟨v,ev⟩,0,fun h => nv (congrArg Subtype.val h)⟩⟩
  have hx := Module.finrank_pos (R := ℤ_[p]) (M := U)
  have hy := Module.finrank_pos (R := ℤ_[p]) (M := V)
  have he := e.finrank_eq
  rw [Module.finrank_prod] at he
  refine ⟨X,Y,e.symm,fun a x => ?_,show Module.finrank ℤ_[p] U < _ from by omega,
    show Module.finrank ℤ_[p] V < _ from by omega⟩
  apply e.injective
  rw [LinearEquiv.coe_coe,e.apply_symm_apply]
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact map_add (M.ρ a) u.val v.val

def diagonalSplit (M : Lat ℤ_[p] G) (Q : Subgroup G) : Prop :=
  ∃ (N P : Lat ℤ_[p] G) (e : M.V ≃ₗ[ℤ_[p]] N.V × P.V),
    intertwines M (pairLat N P) e.toLinearMap ∧ selectedComponents N Q ∧
    latProj (resLat P Q.subtype) ∧ ∀ J : Subgroup G, ¬Q ≤ J → latProj (resLat N J.subtype)

theorem split_sum (e : M.V ≃ₗ[ℤ_[p]] X.V × Y.V)
    (he : intertwines M (pairLat X Y) e.toLinearMap)
    (hx : diagonalSplit X Q) (hy : diagonalSplit Y Q) : diagonalSplit M Q := by
  obtain ⟨A,B,u,hu,ha,hb,hx'⟩ := hx
  obtain ⟨C,D,v,hv,hc,hd,hy'⟩ := hy
  let s := (e.trans (u.prodCongr v)).trans (LinearEquiv.prodProdProdComm ℤ_[p] _ _ _ _)
  refine ⟨pairLat A C,pairLat B D,s,?_,selected_sum ha hc,
    proj_pair hb hd,fun J h => proj_pair (hx' J h) (hy' J h)⟩
  intro g x
  have h (g x) : e (M.ρ g x) = (X.ρ g (e x).1,Y.ρ g (e x).2) := he g x
  have h1 (g x) : u (X.ρ g x) = (A.ρ g (u x).1,B.ρ g (u x).2) := hu g x
  have h2 (g x) : v (Y.ρ g x) = (C.ρ g (v x).1,D.ρ g (v x).2) := hv g x
  simp only [s,LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.prodProdProdComm_apply,
    LinearEquiv.prodCongr_apply,h,h1,h2]
  rfl

theorem proj_null (p : ℕ) [Fact p.Prime] (k : K →* G) :
    latProj (resLat (nullLat p G) k) := by
  let V := (resLat (nullLat p G) k).ρ.asModule
  have : Subsingleton V := inferInstanceAs (Subsingleton (Fin 0 → ℤ_[p]))
  have := Module.Free.of_subsingleton (MonoidAlgebra ℤ_[p] K) V
  exact inferInstanceAs (Module.Projective (MonoidAlgebra ℤ_[p] K) V)

theorem select_summands [Fintype G] [Fintype T] (r : G →* T) (t : T)
    (ht : ∀ x, x ∈ Subgroup.zpowers t) (Q : Subgroup G)
    (hc : Q ≤ Subgroup.center G) (hp : Nat.card Q = p)
    (M : Lat ℤ_[p] G) (h : latProj (resLat M r.ker.subtype)) : diagonalSplit M Q := by
  suffices ∀ n : ℕ, ∀ X : Lat ℤ_[p] G, Module.finrank ℤ_[p] X.V ≤ n →
      latProj (resLat X r.ker.subtype) → diagonalSplit X Q from this _ _ le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hn hx
    by_cases hi : indecomposable X.ρ
    · let O := nullLat p G
      by_cases hu : latProj (resLat X Q.subtype)
      · let e : X.V ≃ₗ[ℤ_[p]] O.V × X.V := LinearEquiv.uniqueProd.symm
        refine ⟨O,X,e,?_,?_,hu,fun J _ => proj_null p J.subtype⟩
        · exact fun _ _ => Prod.ext (Subsingleton.elim _ _) rfl
        · refine ⟨Empty,inferInstance,fun _ => X,fun _ => 0,fun a => a.elim,
            fun a => a.elim,fun a => a.elim,fun _ => 0,fun a => a.elim,fun a => a.elim,fun _ => Subsingleton.elim _ _⟩
      · let e : X.V ≃ₗ[ℤ_[p]] X.V × O.V := LinearEquiv.prodUnique.symm
        refine ⟨X,O,e,?_,?_,proj_null p Q.subtype,
          lemma8_restriction r t ht X hx hi Q hc hp hu⟩
        · exact fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
        · exact ⟨Unit,inferInstance,fun _ => X,fun _ => LinearMap.id,fun _ _ _ => rfl,
            fun _ => hi,fun _ => hu,fun _ => LinearMap.id,fun _ _ _ => rfl,fun _ _ => rfl,fun v => by simp⟩
    · obtain ⟨A,B,e,he,ha,hb⟩ := split_smaller X hi
      obtain ⟨u,v⟩ := proj_pieces r.ker.subtype e he hx
      exact split_sum e he (ih _ (ha.trans_le hn) _ le_rfl u) (ih _ (hb.trans_le hn) _ le_rfl v)

end PrimeOrder
