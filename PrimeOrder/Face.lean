module
public import PrimeOrder.Insertion

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R G K I E : Type} [CommRing R] [IsDomain R] [Group G] [Group K] [Group E]
  [Fintype I] [LinearOrder I] {n : ℕ}
  (A : Translations G K I) {L : Loop R K n} (F : Frame (line R K) (n+1))

omit [IsDomain R] in
theorem corner_empty (I : Type) [Fintype I] [LinearOrder I] : corner (I := I) F ∅ = gridBase I F := by
  unfold corner gridBase
  congr 1

omit [IsDomain R] in
theorem corner_full (I : Type) [Fintype I] [LinearOrder I] : corner (I := I) F univ = gridTop I F := by
  unfold corner gridTop
  congr 1
  funext i
  simp [corners]

omit [IsDomain R] in
theorem corner_bot (s : Finset I) (i : I) (hi : i ∉ s) :
    (insertFrame F s i).comp F.i = scalarLine (corner F s) := by
  apply LinearMap.ext_ring
  rw [LinearMap.comp_apply,inserted_frame]
  have e : F.coord (F.i 1) = corners F s i := by simp [corners,hi,frameBase]
  rw [e,Function.update_eq_self]
  exact (one_smul R _).symm

omit [IsDomain R] in
theorem corner_top (s : Finset I) (i : I) :
    (insertFrame F s i).comp F.z = scalarLine (corner F (insert i s)) := by
  apply LinearMap.ext_ring
  rw [LinearMap.comp_apply,inserted_frame]
  have e : Function.update (corners F s) i (F.coord (F.z 1)) = corners F (insert i s) := by
    funext j
    by_cases h : j = i <;> simp [h,corners,frameTop]
  rw [e]
  exact (one_smul R _).symm

theorem corner_route (h : route F.U F.D F.P 0 L F.i F.z) (hn : Even (n+1))
    (s : Finset I) (i : I) (hi : i ∉ s) (k : E →* K) (l : E →* G)
    (hp : ∀ g, A.perm (l g) i = i) (hoff : ∀ g, A.offset (l g) i = k g)
    (hs : ∀ g j, A.perm (l g) j ∈ s ↔ j ∈ s) :
    route (resLat (totalLat A F) l) (totalGrid A F).D
      (memberAt (U := totalLat A F) (totalGrid A F)) (s.card*(n+1))
      (resExt k L) (scalarLine (corner F s)) (scalarLine (corner F (insert i s))) := by
  rw [← corner_top,← corner_bot F s i hi]
  apply route_map (k := s.card*(n+1)) (route_res h k)
  · intro m x hx
    obtain ⟨w,hw,_,hv⟩ := insertion_data F hn s i hi m x hx
    rw [inserted_frame,← hw]
    exact pure_mem _ w hv
  · exact insert_boundary F hn s i hi
  · intro m x hx g
    have e := insert_action A F hn s i hi m x hx (l g) (hp g) (hs g)
    rw [hoff] at e
    exact e.symm

theorem corner_first (h : route F.U F.D F.P 0 L F.i F.z) (hn : Even (n+1))
    (i : I) (k : K →* G) (hp : ∀ g, A.perm (k g) i = i ∧ A.offset (k g) i = g) :
    route (resLat (totalLat A F) k) (totalGrid A F).D
      (memberAt (U := totalLat A F) (totalGrid A F)) 0 L
      (scalarLine (gridBase I F)) (scalarLine (corner F {i})) := by
  have u := corner_route A F h hn ∅ i (by simp) (MonoidHom.id K) k
    (fun g => (hp g).1) (fun g => (hp g).2) (by simp)
  have idres {n : ℕ} {V W : Lat R K} (E : Extension n V W) : resExt (MonoidHom.id K) E = E := by
    induction n generalizing V with
    | zero => rfl
    | succ n ih => simp only [resExt,ih];rfl
  rw [idres,corner_empty,card_empty,zero_mul] at u
  exact u

end PrimeOrder
