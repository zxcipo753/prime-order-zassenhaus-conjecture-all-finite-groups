module
public import PrimeOrder.Grid

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R G K I C : Type} [CommRing R] [Group G] [Group K] {n : ℕ}
  [Fintype I] [LinearOrder I] [Fintype C]
  (A : Translations G K I) (F : Frame (line R K) n)

def corners (s : Finset I) (i : I) := if i ∈ s then frameTop F else frameBase F

abbrev corner (s : Finset I) := pureCoeffs (corners F s)

def insertMap (v : I → C → R) (i : I) : (C → R) →ₗ[R] ((I → C) → R) where
  toFun x t := x (t i) * ∏ j ∈ univ.erase i, v j (t j)
  map_add' := by intro x y; funext t; simp [add_mul]
  map_smul' := by intro r x; funext t; simp [mul_assoc]

omit [Fintype C] in
theorem inserted (v : I → C → R) (i : I) (x : C → R) :
    insertMap v i x = pureCoeffs (Function.update v i x) := by
  funext t
  rw [pureCoeffs,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  change x (t i) * _ = _
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

omit [Fintype C] in
theorem trivial_signs {w : I → ℕ} {i : I} (h : ∀ j, j ≠ i → Even (w j)) (σ : Equiv.Perm I) :
    crossing σ (fun j => w j) = 0 ∧ initialBits (fun j => w j) i = 0 := by
  have z (j) (ne : j ≠ i) : (w j : ZMod 2) = 0 := by
    obtain ⟨a,e⟩ := h j ne
    rw [e,Nat.cast_add,bit_double]
  constructor
  · apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k _
    by_cases e : j = i
    · by_cases f : k = i
      · simp [inversionBit,prior,e,f]
      · simp only [z k f,mul_zero]
    · simp only [z j e,mul_zero,zero_mul]
  · apply sum_eq_zero
    intro j _
    by_cases e : j = i
    · simp [e,prior]
    · simp only [z j e,mul_zero]

def insertFrame (s : Finset I) (i : I) : F.U.V →ₗ[R] ((I → F.C) → R) :=
  (insertMap (corners F s) i).comp F.coord.toLinearMap

theorem inserted_frame (s : Finset I) (i : I) (v) :
    insertFrame F s i v = pureCoeffs (Function.update (corners F s) i (F.coord v)) :=
  inserted _ _ _

theorem insertion_data (hn : Even n) (s : Finset I) (i : I) (hi : i ∉ s)
    (m x) (hx : F.P m x) :
    ∃ w : I → ℕ, ∑ j, w j = s.card*n + m ∧ (∀ j, j ≠ i → Even (w j)) ∧
    ∀ j, supported F.d (w j) (Function.update (corners F s) i (F.coord x) j) := by
  let w (j : I) := (if j ∈ s then n else 0) + if j = i then m else 0
  refine ⟨w,?_,?_,?_⟩
  · unfold w
    rw [sum_add_distrib,← sum_filter]
    simp
  · intro j h
    by_cases e : j ∈ s <;> simp [w,e,h,hn]
  · intro j
    by_cases e : j = i
    · subst j
      simpa [w,hi] using (F.grade _ _).mp hx
    rw [Function.update_of_ne e]
    by_cases h : j ∈ s
    · simpa [w,e,h,corners,frameTop] using (F.grade _ _).mp (F.top 1)
    · simpa [w,e,h,corners,frameBase] using (F.grade _ _).mp (F.bottom 1)

theorem insert_boundary (hn : Even n) (s : Finset I) (i : I) (hi : i ∉ s)
    (m x) (hx : F.P m x) :
    totalBoundary I F.d (frameD F) (insertFrame F s i x) = insertFrame F s i (F.D x) := by
  obtain ⟨w,_,he,hv⟩ := insertion_data F hn s i hi m x hx
  rw [inserted_frame,inserted_frame,totalBoundary,LinearMap.sum_apply,Fintype.sum_eq_single i]
  · rw [pure_slot _ _ _ hv,(trivial_signs he (Equiv.refl _)).2,Function.update_self,
      frame_db,Function.update_idem,show paritySign R 0 = 1 by rfl,one_smul]
  · intro j hj
    have hz : frameD F (corners F s j) = 0 := by
      by_cases e : j ∈ s
      · simp only [corners,e,ite_true,frameTop,frame_db,F.topCycle,map_zero]
      simp only [corners,e,ite_false,frameBase,frame_db,F.botCycle,map_zero]
    rw [pure_slot _ _ _ hv,Function.update_of_ne hj,hz]
    apply smul_eq_zero_of_right
    funext t
    exact prod_eq_zero (mem_univ j) (by simp)

theorem insert_action (hn : Even n) (s : Finset I) (i : I) (hi : i ∉ s)
    (m x) (hx : F.P m x) (g : G) (hp : A.perm g i = i)
    (hs : ∀ j, A.perm g j ∈ s ↔ j ∈ s) :
    (totalLat A F).ρ g (insertFrame F s i x) = insertFrame F s i (F.U.ρ (A.offset g i) x) := by
  obtain ⟨w,_,he,hv⟩ := insertion_data F hn s i hi m x hx
  rw [inserted_frame,inserted_frame]
  change gradedPerm F.d (A.perm g) (fun j => frameAction F (A.offset g j)) _ = _
  rw [graded_pure _ _ _ _ hv,(trivial_signs he _).1,show paritySign R 0 = 1 by rfl,one_smul]
  congr 1
  funext j
  obtain ⟨j,rfl⟩ := (A.perm g).surjective j
  simp only [reorder,Equiv.symm_apply_apply]
  by_cases e : j = i
  · subst j
    rw [hp,Function.update_self,Function.update_self,frame_action_apply]
  have ne : A.perm g j ≠ i := hp ▸ (A.perm g).injective.ne e
  rw [Function.update_of_ne e,Function.update_of_ne ne,corners,corners]
  simp only [hs]
  by_cases u : j ∈ s
  · rw [ite_eq_left u,frameTop,frame_action_apply,← F.eqz];rfl
  · rw [ite_eq_right u,frameBase,frame_action_apply,← F.eqi];rfl

end PrimeOrder
