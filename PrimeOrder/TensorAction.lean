module
public import PrimeOrder.CosetAction
public import PrimeOrder.TensorExact
public import Mathlib.RepresentationTheory.Basic

@[expose] public section
noncomputable section
open Function Finset
namespace PrimeOrder

variable {W E I R : Type*} [CommGroup W] [Group E] [CommRing R]

def translate (u : W) : Cell W → Cell W
  | none => none
  | some (b,w) => some (b,u*w)

def move (A : Translations E W I) (g : E) (t : I → Cell W) (j : I) : Cell W :=
  let i := (A.perm g).symm j
  translate (A.offset g i) (t i)

theorem move_at (A : Translations E W I) (g : E) (t : I → Cell W) (i : I) :
    move A g t (A.perm g i) = translate (A.offset g i) (t i) := by simp [move]

theorem level_move (A : Translations E W I) (g : E) (t : I → Cell W) (i : I) :
    level (move A g t (A.perm g i)) = level (t i) := by
  rw [move_at]
  rcases t i with _|⟨_|_,w⟩ <;> rfl

theorem move_one (A : Translations E W I) (t : I → Cell W) : move A 1 t = t := by
  funext i
  simp only [move,A.perm_one,A.offset_one,Equiv.refl_symm,Equiv.refl_apply]
  rcases t i with _|⟨b,w⟩ <;> simp [translate]

theorem move_mul (A : Translations E W I) (g h : E) (t : I → Cell W) :
    move A (g*h) t = move A g (move A h t) := by
  funext j
  obtain ⟨i,rfl⟩ := (A.perm (g*h)).surjective j
  rw [move_at,A.perm_mul,Equiv.trans_apply,move_at,move_at,A.offset_mul]
  rcases t i with _|⟨b,w⟩ <;> simp [translate,mul_assoc]

variable [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
theorem weight_move (A : Translations E W I) (g : E) (t : I → Cell W) :
    weight level (move A g t) = weight level t := by
  symm
  exact Fintype.sum_equiv (A.perm g) _ _ (fun i => (level_move A g t i).symm)

omit [Fintype I] in
theorem move_update (A : Translations E W I) (g : E) (t : I → Cell W) (i : I) (c : Cell W) :
    move A g (update t i c) = update (move A g t) (A.perm g i) (translate (A.offset g i) c) := by
  funext j
  obtain ⟨k,rfl⟩ := (A.perm g).surjective j
  by_cases h : k = i
  · subst k; rw [move_at,update_self,update_self]
  · rw [update_of_ne ((A.perm g).injective.ne h),move_at,move_at,update_of_ne h]

def signedAction (R : Type*) [CommRing R] (A : Translations E W I) :
    Representation R E ((I → Cell W) → R) where
  toFun g :=
    { toFun := fun x t => paritySign R (crossing (A.perm g⁻¹) (bits level t)) * x (move A g⁻¹ t)
      map_add' := by intro x y; funext t; simp [mul_add]
      map_smul' := by intro a x; funext t; simp [mul_left_comm] }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext t
    simp [A.perm_one,crossing_identity,move_one,paritySign]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext t
    simp only [mul_inv_rev,Module.End.mul_apply,LinearMap.coe_mk,AddHom.coe_mk,
      A.perm_mul,move_mul]
    rw [crossing_compose _ _ _ (bits level (move A g⁻¹ t)) (fun i => by
      simp only [bits,level_move]),sign_add,mul_assoc]

theorem signed_apply (A : Translations E W I) (g : E) (x : (I → Cell W) → R) (t : I → Cell W) :
    signedAction R A g x t =
    paritySign R (crossing (A.perm g⁻¹) (bits level t)) * x (move A g⁻¹ t) := rfl

theorem signed_degree (A : Translations E W I) (g : E) {n : ℕ} {x : (I → Cell W) → R}
    (hx : x ∈ layer R I level n) : signedAction R A g x ∈ layer R I level n := by
  intro t ht
  rw [signed_apply,hx _ (by rw [weight_move]; exact ht),mul_zero]

variable [Fintype W]

theorem wheel_translate (v u : W) (x : Cell W → R) (a : Cell W) :
    wheel R v (fun c => x (translate u c)) a = wheel R v x (translate u a) := by
  rcases a with _|⟨_|_,w⟩
  · exact Equiv.sum_comp (Equiv.mulLeft u) (fun w => x (some (false,w)))
  · simp [wheel,translate,mul_left_comm]
  · rfl

theorem signed_slot (v : W) (A : Translations E W I) (g : E) (x : (I → Cell W) → R)
    (i : I) (t : I → Cell W) :
    slot level (wheel R v) i (signedAction R A g x) t =
    signedAction R A g (slot level (wheel R v) (A.perm g⁻¹ i) x) t := by
  let σ := A.perm g⁻¹
  let u := bits level t
  let t' := move A g⁻¹ t
  let w := bits level t'
  have hw (j : I) : w (σ j) = u j := by simp only [w,u,t',σ,bits,level_move]
  rw [slot_apply,signed_apply,slot_apply,move_at,← wheel_translate]
  rw [expand_entry,expand_entry,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hb : entry (wheel R v) (t i) b = 0
  · simp [hb]
  have he := wheel_degree R v (t i) b hb
  have hbit : u i + (level b : ZMod 2) = 1 := by
    change (level (t i) : ZMod 2) + _ = _
    rw [show level b = level (t i) + 1 by omega,Nat.cast_add,Nat.cast_one,
      ← add_assoc,bit_double,zero_add]
  rw [signed_apply,bits_update,crossing_change σ u w i hw _ hbit,move_update]
  have odd : paritySign R (initialBits u i) * paritySign R
      (crossing σ u + (initialBits u i + initialBits w (σ i))) =
      paritySign R (crossing σ u) * paritySign R (initialBits w (σ i)) := by
    rw [← sign_add,← sign_add,add_left_comm,← add_assoc (initialBits u i),bit_double,zero_add]
  dsimp [σ,u,w,t'] at odd
  rw [← mul_assoc,← mul_assoc, mul_right_comm _ (entry _ _ _),odd]
  ring

theorem boundary_equivariant (v : W) (A : Translations E W I) (g : E) (x : (I → Cell W) → R) :
    totalBoundary I level (wheel R v) (signedAction R A g x) =
    signedAction R A g (totalBoundary I level (wheel R v) x) := by
  unfold totalBoundary
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply Fintype.sum_equiv (A.perm g⁻¹)
  exact fun i => funext (signed_slot v A g x i)

end PrimeOrder
