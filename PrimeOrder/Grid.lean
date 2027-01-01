module
public import PrimeOrder.Intervals

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R G K I : Type} [CommRing R] [Group G] [Group K] {n : ℕ}
  [Fintype I] [LinearOrder I] (A : Translations G K I)
  (F : Frame (line R K) n)

abbrev totalLat : Lat R G :=
  ⟨(I → F.C) → R,boxAction A F.d (frameAction F) (frame_preserves F)⟩

abbrev frameBase := F.coord (F.i 1)

variable (I) in
abbrev gridSize (n : ℕ) := Fintype.card I * n

variable (I) in
abbrev gridTop := pureCoeffs (I := I) fun _ => frameTop F

variable (I) in
abbrev gridBase := pureCoeffs (I := I) fun _ => frameBase F

variable (I) in
omit [LinearOrder I] in
theorem grid_top_mem : gridTop I F ∈ layer R I F.d (gridSize I n) := by
  have h := pure_mem (I := I) (fun _ => frameTop F) (fun _ => n)
    (fun _ => (F.grade n _).mp (F.top 1))
  simpa [gridSize] using h

variable (I) in
omit [LinearOrder I] in
theorem grid_base_mem : gridBase I F ∈ layer R I F.d 0 := by
  have h := pure_mem (I := I) (fun _ => frameBase F) (fun _ => 0)
    (fun _ => (F.grade 0 _).mp (F.bottom 1))
  simpa using h

variable [IsDomain R]

theorem frame_index : Nonempty F.C := by
  by_contra h
  have e : F.coord (F.i 1) = F.coord (F.i 0) := funext fun c => (h ⟨c⟩).elim
  exact one_ne_zero (F.inj (F.coord.injective e))

def totalGrid : Graded (totalLat A F) (gridSize I n) where
  V := layer R I F.d
  D := totalBoundary I F.d (frameD F)
  act m g _ hx := perm_preserves _ _ (fun _ => frame_preserves F _) m hx
  eqD g x := (box_action_chain A _ _ (frame_preserves F) (frame_lowers F) (frame_chain F) g x).symm
  low _ _ hx := box_degree (frame_lowers F) hx
  square := total_square (frame_lowers F) (frame_square F)
  exactAt m hm x hx hz := by
    obtain ⟨c⟩ := frame_index F
    obtain ⟨y,hy,b,hb⟩ := box_cycles (frame_lowers F) (frame_raises F)
      (frame_square F) (frameR F) (frame_homotopy F) c hx hz
    refine ⟨y,hy,Eq.symm (sub_eq_zero.mp ?_)⟩
    have hu := Submodule.sub_mem _ hx (box_degree (frame_lowers F) hy)
    have hv := Submodule.smul_mem (layer R I F.d _) b (grid_top_mem I F)
    rw [← show x - totalBoundary I F.d (frameD F) y = b • gridTop I F from hb] at hv
    funext t
    by_cases h : weight F.d t = m
    · exact hv t (h.trans_ne hm.ne)
    · exact hu t h

omit [IsDomain R] in
theorem pure_fixed {x : F.C → R} {m : ℕ} (hx : supported F.d m x)
    (hm : Even m) (he : ∀ k, frameAction F k x = x) (g : G) :
    (totalLat A F).ρ g (pureCoeffs fun _ => x) = pureCoeffs fun _ => x := by
  change gradedPerm F.d (A.perm g) (fun i => frameAction F (A.offset g i))
    (pureCoeffs fun _ => x) = _
  rw [graded_pure _ _ _ (fun _ => m) (fun _ => hx)]
  have zero : (m : ZMod 2) = 0 := by obtain ⟨l,rfl⟩ := hm; rw [Nat.cast_add,bit_double]
  have eq : reorder (A.perm g) (fun i => frameAction F (A.offset g i)) (fun _ => x) =
      (fun _ => x) := funext fun _ => he _
  rw [eq]
  simp [zero,crossing,paritySign]

omit [IsDomain R] in
theorem pure_cycle {x : F.C → R} {m : ℕ} (hx : supported F.d m x)
    (h : frameD F x = 0) :
    totalBoundary I F.d (frameD F) (pureCoeffs fun _ => x) = 0 := by
  rw [totalBoundary,LinearMap.sum_apply]
  apply sum_eq_zero
  intro i hi
  rw [pure_slot _ _ (fun _ => m) (fun _ => hx),h]
  have he : pureCoeffs (Function.update (fun _ => x) i 0) = 0 := by
    funext t
    exact prod_eq_zero hi (by simp)
  rw [he,smul_zero]

abbrev scalarLine {V : Type} [AddCommGroup V] [Module R V] (v : V) : R →ₗ[R] V :=
  (LinearMap.id : R →ₗ[R] R).smulRight v

theorem grid_top_cycles (hn : Even n) :
    cycleID (X := line R G) (totalGrid A F) (gridSize I n) (scalarLine (gridTop I F)) := by
  have ht := (F.grade n _).mp (F.top 1)
  have hc : frameD F (frameTop F) = 0 := by rw [frameTop,frame_db,F.topCycle,map_zero]
  have he (k) : frameAction F k (frameTop F) = frameTop F := by
    rw [frameTop,frame_action_apply,← F.eqz];rfl
  have hr : frameR F (frameTop F) = 1 := by
    rw [frameR,frameTop,LinearMap.comp_apply,LinearEquiv.coe_coe,F.coord.symm_apply_apply,F.rz]
  refine ⟨fun g a => ?_,fun a b h => ?_,fun x => ⟨fun hx => ?_,?_⟩⟩
  · change a • gridTop I F = (totalLat A F).ρ g (a • gridTop I F)
    rw [map_smul,pure_fixed A F ht hn he]
  · have hu := congrArg (evalPower I (frameR F)) (show a • gridTop I F = b • gridTop I F from h)
    simpa [gridTop,eval_pure,hr] using hu
  · obtain ⟨c⟩ := frame_index F
    obtain ⟨y,hy,b,hb⟩ := box_cycles (frame_lowers F) (frame_raises F)
      (frame_square F) (frameR F) (frame_homotopy F) c hx.1 hx.2
    have hy0 : y = 0 := by
      funext t
      have h : weight F.d t ≤ gridSize I n := by
        unfold weight gridSize
        simpa using (sum_le_sum (s := (univ : Finset I)) (f := fun i => F.d (t i))
          (g := fun _ => n) fun i _ => F.bd _)
      exact hy t (Nat.ne_of_lt (Nat.lt_succ_of_le h))
    rw [hy0,map_zero,sub_zero] at hb
    exact ⟨b,hb.symm⟩
  · rintro ⟨a,rfl⟩
    refine ⟨Submodule.smul_mem _ a (grid_top_mem I F),?_⟩
    change totalBoundary I F.d (frameD F) (a • gridTop I F) = 0
    rw [map_smul,pure_cycle F ht hc,smul_zero]

omit [LinearOrder I] [IsDomain R] in
theorem base_expansion (t : I → F.C) (ht : weight F.d t = 0) :
    ∃ b : R, b • gridBase I F = (Pi.basisFun R (I → F.C)) t := by
  have h0 (i) : F.d (t i) = 0 :=
    Nat.eq_zero_of_le_zero (ht ▸ (single_le_sum (f := fun j => F.d (t j))
      (fun j _ => Nat.zero_le _) (mem_univ i)))
  have e (i) : ∃ b : R, b • frameBase F = Pi.basisFun R F.C (t i) := by
    obtain ⟨x,hx⟩ := F.coord.surjective (Pi.basisFun R F.C (t i))
    have h : F.P 0 x := by
      rw [F.grade,hx,← h0 i]
      exact basis_supported R F.d (t i)
    obtain ⟨b,rfl⟩ := F.shape x h
    refine ⟨b,?_⟩
    rw [frameBase,← map_smul,← map_smul]
    exact (by simpa only [show (b • (1 : R)) = b from mul_one b] using hx)
  choose b hb using e
  refine ⟨∏ i, b i,?_⟩
  rw [← pure_basis,show (fun i => Pi.basisFun R F.C (t i)) = (fun i => b i • frameBase F) from
    funext fun i => (hb i).symm]
  funext v
  simp only [gridBase,pureCoeffs,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]

theorem grid_base_cycles :
    cycleID (X := line R G) (totalGrid A F) 0 (scalarLine (gridBase I F)) := by
  have ht := (F.grade 0 _).mp (F.bottom 1)
  have hc : frameD F (frameBase F) = 0 := by rw [frameBase,frame_db,F.botCycle,map_zero]
  have he (k) : frameAction F k (frameBase F) = frameBase F := by
    rw [frameBase,frame_action_apply,← F.eqi];rfl
  refine ⟨fun g a => ?_,fun a b h => ?_,fun x => ⟨fun hx => ?_,?_⟩⟩
  · change a • gridBase I F = (totalLat A F).ρ g (a • gridBase I F)
    rw [map_smul,pure_fixed A F ht (show Even 0 from ⟨0,rfl⟩) he]
  · have hn : frameBase F ≠ 0 := by
      intro e
      exact one_ne_zero (F.inj (F.coord.injective (by rw [map_zero,map_zero]; exact e)))
    obtain ⟨c,hc'⟩ := Function.ne_iff.mp hn
    have hu : gridBase I F (fun _ => c) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hc'
    exact mul_right_cancel₀ hu (congrFun h (fun _ => c))
  · change ∃ b : R, scalarLine (gridBase I F) b = x
    change x ∈ LinearMap.range (scalarLine (gridBase I F))
    change x ∈ layer R I F.d 0 ∧ _ at hx
    have ex : x = ∑ t, x t • (Pi.basisFun R (I → F.C)) t := by
      simpa only [Pi.basisFun_repr] using ((Pi.basisFun R (I → F.C)).sum_repr x).symm
    rw [ex]
    apply Submodule.sum_mem
    intro t _
    by_cases e : weight F.d t = 0
    · apply Submodule.smul_mem
      exact base_expansion F t e
    · rw [hx.1 _ e,zero_smul]
      exact Submodule.zero_mem _
  · rintro ⟨a,rfl⟩
    refine ⟨Submodule.smul_mem _ a (grid_base_mem I F),?_⟩
    change totalBoundary I F.d (frameD F) (a • gridBase I F) = 0
    rw [map_smul,pure_cycle F ht hc,smul_zero]

end PrimeOrder
