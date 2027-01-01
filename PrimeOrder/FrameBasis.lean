module
public import PrimeOrder.Frames

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R G : Type} [CommRing R] [Group G] {X : Lat R G} {n : ℕ}

theorem extension_frame (A : Extension n X (line R G)) :
    ∃ L : Frame X (n+1), route L.U L.D L.P 0 A L.i L.z := by
  induction n generalizing X with
  | zero =>
    obtain ⟨L,u,h,e,_⟩ := prepend_frame (initialFrame R G) A
    refine ⟨L,?_⟩
    rw [← e]
    exact h
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih A.2.2
    obtain ⟨L,u,h,e,hp,hd,he⟩ := prepend_frame F A.2.1
    have t := route_map (E := L.D) (L := L.P) (V := L.U) hF u hp
      (fun _ x _ => hd x) (fun _ x _ g => he g x)
    rw [e] at t
    exact ⟨L,_,h,t⟩

variable (F : Frame X n)

def frameAction : Representation R G (F.C → R) where
  toFun g := F.coord.conj (F.U.ρ g)
  map_one' := by
    apply LinearMap.ext
    intro x
    simp [LinearEquiv.conj_apply_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [LinearEquiv.conj_apply_apply]

theorem frame_action_apply (g : G) (x : F.U.V) :
    frameAction F g (F.coord x) = F.coord (F.U.ρ g x) := by
  change F.coord.conj (F.U.ρ g) (F.coord x) = _
  rw [LinearEquiv.conj_apply_apply,F.coord.symm_apply_apply]

abbrev frameD := F.coord.conj F.D
abbrev frameS := F.coord.conj F.S

theorem frame_db (v : F.U.V) : frameD F (F.coord v) = F.coord (F.D v) := by
  rw [frameD,LinearEquiv.conj_apply_apply,F.coord.symm_apply_apply]

theorem frame_sb (v : F.U.V) : frameS F (F.coord v) = F.coord (F.S v) := by
  rw [frameS,LinearEquiv.conj_apply_apply,F.coord.symm_apply_apply]

theorem frame_preserves (g : G) : changes F.d (frameAction F g) 0 0 := by
  intro i j
  obtain ⟨x,hx⟩ := F.coord.surjective (Pi.basisFun R F.C j)
  have hu : F.P (F.d j) x := (F.grade _ _).mpr (hx.symm ▸ basis_supported R F.d j)
  unfold entry
  rw [← hx,frame_action_apply]
  exact fun ne => ((F.grade _ _).mp (F.act _ _ hu g) _ ne).symm

theorem frame_lowers : changes F.d (frameD F) 0 1 := by
  intro i j
  obtain ⟨x,hx⟩ := F.coord.surjective (Pi.basisFun R F.C j)
  have hu : F.P (F.d j) x := (F.grade _ _).mpr (hx.symm ▸ basis_supported R F.d j)
  unfold entry
  rw [← hx,frame_db]
  exact F.lower _ _ hu i

theorem frame_raises : changes F.d (frameS F) 1 0 := by
  intro i j
  obtain ⟨x,hx⟩ := F.coord.surjective (Pi.basisFun R F.C j)
  have hu : F.P (F.d j) x := (F.grade _ _).mpr (hx.symm ▸ basis_supported R F.d j)
  unfold entry
  rw [← hx,frame_sb]
  exact fun ne => ((F.grade _ _).mp (F.raise _ _ hu) _ ne).symm

theorem frame_square (x : F.C → R) : frameD F (frameD F x) = 0 := by
  obtain ⟨v,rfl⟩ := F.coord.surjective x
  rw [frame_db,frame_db,F.sqr,map_zero]

theorem frame_chain (g : G) (x : F.C → R) :
    frameAction F g (frameD F x) = frameD F (frameAction F g x) := by
  obtain ⟨v,rfl⟩ := F.coord.surjective x
  rw [frame_db,frame_action_apply,frame_action_apply,frame_db,F.eqd]

abbrev frameR := F.r.comp F.coord.symm.toLinearMap
abbrev frameTop := F.coord (F.z 1)

theorem frame_homotopy (x : F.C → R) :
    frameD F (frameS F x) + frameS F (frameD F x) = x - frameR F x • frameTop F := by
  obtain ⟨v,rfl⟩ := F.coord.surjective x
  rw [frame_sb,frame_db,frame_db,frame_sb,← map_add,F.hom,map_sub,frameR,frameTop,
    LinearMap.comp_apply,LinearEquiv.coe_coe,F.coord.symm_apply_apply,← map_smul,← map_smul,smul_eq_mul,mul_one]

end PrimeOrder
