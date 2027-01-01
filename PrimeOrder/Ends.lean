module
public import PrimeOrder.TensorFree

@[expose] public section
noncomputable section
open Function Finset
namespace PrimeOrder

variable {W E I R : Type*} [CommGroup W] [Group E] [CommRing R] [Fintype I] [LinearOrder I]

def vertex (i : I) (w : W) : I → Cell W := update (fun _ => none) i (some (false,w))

omit [Fintype I] [CommGroup W] in
theorem vertex_eq (i j : I) (w u : W) : vertex i w = vertex j u ↔ i = j ∧ w = u := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have eq := congrFun h i
  by_cases e : i = j
  · subst j; simpa [vertex] using eq
  · simp [vertex,e] at eq

omit [CommGroup W] in
theorem vertex_weight (i : I) (w : W) : weight level (vertex i w) = 1 := by
  simpa [weight,level,vertex] using weight_update level (fun _ : I => none) i (some (false,w))

omit [Fintype I] in
theorem move_vertex (A : Translations E W I) (g : E) (i : I) (w : W) :
    move A g (vertex i w) = vertex (A.perm g i) (A.offset g i * w) := by
  have eq : move A g (fun _ => none) = fun _ => none := rfl
  rw [vertex,move_update,eq]; rfl

omit [CommGroup W] in
theorem vertex_sign (σ : Equiv.Perm I) (i : I) (w : W) :
    crossing σ (bits level (vertex i w)) = 0 := by
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro k _
  by_cases h : j = i <;> by_cases e : k = i <;>
    simp [h,e,bits,vertex,level,inversionBit,prior]

open scoped Classical in
def vertexMap (R : Type*) [CommRing R] (W : Type*) [One W] (i : I) :
    R →ₗ[R] layer R I (level (W := W)) 1 where
  toFun a := ⟨fun t => if t = vertex i 1 then a else 0,by
    intro t ht
    have h : t ≠ vertex i 1 := fun e => ht (e ▸ vertex_weight _ _)
    simp [h]⟩
  map_add' a b := by
    apply Subtype.ext; funext t
    by_cases h : t = vertex i (1 : W) <;> simp [h]
  map_smul' a b := by
    apply Subtype.ext; funext t
    by_cases h : t = vertex i (1 : W) <;> simp [h]

theorem vertex_fixed (A : Translations E W I) (g : E) (i : I)
    (hi : A.perm g i = i) (hk : A.offset g i = 1) (a : R) :
    layerAction R A 1 g (vertexMap R W i a) = vertexMap R W i a := by
  classical
  have h : move A g (vertex i 1) = vertex i 1 := by rw [move_vertex,hi,hk,one_mul]
  have hi' : move A g⁻¹ (vertex i 1) = vertex i 1 := by
    simpa [← move_mul,move_one] using congrArg (move A g⁻¹) h.symm
  apply Subtype.ext
  funext t
  change signedAction R A g (vertexMap R W i a).val t = _
  rw [signed_apply]
  by_cases e : t = vertex i (1 : W)
  · rw [e,hi',vertex_sign]; simp [paritySign]
  · have hne : move A g⁻¹ t ≠ vertex i 1 := by
      intro he
      have hh := congrArg (move A g) he
      rw [← move_mul,mul_inv_cancel,move_one,h] at hh
      exact e hh
    simp [vertexMap,hne,e]

def bottomEval (R I W : Type*) [CommRing R] [Fintype I] :
    layer R I (level (W := W)) 0 →ₗ[R] R :=
  (LinearMap.proj (fun _ => none)).comp (layer R I (level (W := W)) 0).subtype

omit [LinearOrder I] [CommGroup W] in
theorem bottom_injective : Injective (bottomEval R I W) := by
  intro x y h
  apply Subtype.ext
  funext t
  by_cases ht : weight level t = 0
  · rw [(empty_weight _).mp ht]; exact h
  · rw [x.property t ht,y.property t ht]

theorem bottom_fixed (A : Translations E W I) (g : E) (x : layer R I (level (W := W)) 0) :
    bottomEval R I W (layerAction R A 0 g x) = bottomEval R I W x := by
  change signedAction R A g x.val (fun _ => none) = x.val (fun _ => none)
  rw [signed_apply,show move A g⁻¹ (fun _ => none) = fun _ => none from rfl]
  simp [paritySign,crossing,bits,level]

def injectTop (R I W : Type*) [CommRing R] [Fintype I] :
    R →ₗ[R] layer R I (level (W := W)) (Fintype.card I * 2) where
  toFun a := ⟨topChain I W a,by
    intro t ht
    have hn : ¬∀ i, level (t i) = 2 := fun h => ht (full_weight _ h)
    simp [topChain,hn]⟩
  map_add' a b := by
    apply Subtype.ext; funext t
    by_cases h : ∀ i, level (t i) = 2 <;> simp [topChain,h]
  map_smul' a b := by
    apply Subtype.ext; funext t
    by_cases h : ∀ i, level (t i) = 2 <;> simp [topChain,h]

omit [LinearOrder I] in
theorem top_injective : Injective (injectTop R I W) := by
  intro a b he
  have h : topChain I W a (apex I W) = topChain I W b (apex I W) :=
    congrFun (congrArg Subtype.val he) (apex I W)
  simpa [topChain,apex,level] using h

theorem top_fixed (A : Translations E W I) (g : E) (a : R) :
    layerAction R A (Fintype.card I * 2) g (injectTop R I W a) = injectTop R I W a := by
  apply Subtype.ext; funext t
  change signedAction R A g (topChain I W a) t = topChain I W a t
  rw [signed_apply]
  have h : (∀ j, level (move A g⁻¹ t j) = 2) ↔ ∀ i, level (t i) = 2 := by
    rw [← (A.perm g⁻¹).forall_congr_right (q := fun j => level (move A g⁻¹ t j) = 2)]
    simp only [level_move]
  by_cases he : ∀ i, level (t i) = 2
  · have h2 : (2 : ZMod 2) = 0 := by decide
    simp [topChain,h,he,paritySign,crossing,bits,h2]
  · simp [topChain,h,he]

variable [Fintype W]

def boundary (R I : Type*) [CommRing R] [Fintype I] [LinearOrder I] (v : W) (n : ℕ) :
    layer R I (level (W := W)) (n+1) →ₗ[R] layer R I (level (W := W)) n :=
  (totalBoundary I level (wheel R v)).restrict fun _ hx => total_degree v hx

theorem vertex_section (v : W) (i : I) (a : R) :
    bottomEval R I W (boundary R I v 0 (vertexMap R W i a)) = a := by
  classical
  change totalBoundary I level (wheel R v) (vertexMap R W i a).val (fun _ => none) = _
  unfold totalBoundary
  rw [LinearMap.sum_apply,Finset.sum_apply]
  have term (j : I) : slot level (wheel R v) j (vertexMap R W i a).val (fun _ => none) =
      if j = i then a else 0 := by
    rw [slot_apply]
    have e (w : W) : (vertexMap R W i a).val (vertex j w) =
        if j = i ∧ w = 1 then a else 0 := by simp [vertexMap,vertex_eq]
    change _ * (∑ w, (vertexMap R W i a).val (vertex j w)) = _
    simp only [e]
    by_cases h : j = i <;> simp [h,paritySign,initialBits,bits,level]
  simp [term]

end PrimeOrder
