module
public import PrimeOrder.Rotation
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Function Finset

namespace PrimeOrder

def paritySign (R : Type*) [CommRing R] (a : ZMod 2) : R := if a = 0 then 1 else -1

theorem bit_double (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem sign_add (R : Type*) [CommRing R] (a b : ZMod 2) :
    paritySign R (a+b) = paritySign R a * paritySign R b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> simp [paritySign, bit_double]

variable {I : Type*} [LinearOrder I] [Fintype I]

def prior (i j : I) : ZMod 2 := if j < i then 1 else 0

def initialBits (u : I → ZMod 2) (i : I) := ∑ j, prior i j * u j

def inversionBit (σ : Equiv.Perm I) (i j : I) := prior j i * prior (σ i) (σ j)

def crossing (σ : Equiv.Perm I) (u : I → ZMod 2) :=
  ∑ i, ∑ j, inversionBit σ i j * u i * u j

theorem initial_change (u : I → ZMod 2) (i j : I) (b : ZMod 2) :
    initialBits (update u i b) j = initialBits u j + prior j i * (u i + b) := by
  have h (k : I) : prior j k * update u i b k =
      prior j k * u k + if k = i then prior j i * (u i + b) else 0 := by
    by_cases e : k = i
    · subst k
      rw [update_self,ite_eq_left rfl,← mul_add,← add_assoc,bit_double,zero_add]
    · simp [e]
  simp [initialBits,h,sum_add_distrib]

omit [Fintype I] in
theorem inversion_pair (σ : Equiv.Perm I) (i j : I) :
    inversionBit σ i j + inversionBit σ j i = prior i j + prior (σ i) (σ j) := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h <;>
      simp [inversionBit,prior,hij,hij.not_gt,h,h.not_gt]
  · simp [inversionBit,prior]
  · rcases lt_or_gt_of_ne (σ.injective.ne hji.ne) with h|h <;>
      simp [inversionBit,prior,hji,hji.not_gt,h,h.not_gt,bit_double]

theorem crossing_change (σ : Equiv.Perm I) (u v : I → ZMod 2) (i : I)
    (hv : ∀ j, v (σ j) = u j) (b : ZMod 2) (hb : u i + b = 1) :
    crossing σ (update u i b) = crossing σ u + (initialBits u i + initialBits v (σ i)) := by
  have term (j k : I) :
      inversionBit σ j k * update u i b j * update u i b k =
      inversionBit σ j k * u j * u k + (if j = i then inversionBit σ i k * u k else 0) +
        (if k = i then inversionBit σ j i * u j else 0) := by
    have hd : b = u i + 1 := by rw [← hb,← add_assoc,bit_double,zero_add]
    by_cases ej : j = i <;> by_cases ek : k = i
    · subst j k; simp [inversionBit,prior]
    · subst j; simp [ek,hd]; ring
    · subst k; simp [ej,hd]; ring
    · simp [ej,ek]
  unfold crossing initialBits
  rw [← Equiv.sum_comp σ (fun j => prior (σ i) j * v j)]
  simp only [term,sum_add_distrib,hv]
  rw [add_assoc]
  congr 1
  rw [sum_comm (f := fun j k => if j = i then inversionBit σ i k * u k else 0)]
  simp only [sum_ite_eq',mem_univ,ite_true,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← add_mul,inversion_pair,add_mul]

theorem crossing_identity (u : I → ZMod 2) : crossing (Equiv.refl I) u = 0 := by
  have h (i j : I) : inversionBit (Equiv.refl I) i j = 0 := by
    by_cases e : i < j
    · simp [inversionBit,prior,e.not_gt]
    · simp [inversionBit,prior,e]
  simp [crossing,h]

theorem crossing_compose (σ τ : Equiv.Perm I) (u v : I → ZMod 2) (hv : ∀ j, v (σ j) = u j) :
    crossing (σ.trans τ) u = crossing σ u + crossing τ v := by
  let F (i j : I) := inversionBit (σ.trans τ) i j + inversionBit σ i j +
    inversionBit τ (σ i) (σ j)
  have sym (i j : I) : F i j + F j i = 0 := by
    unfold F
    rw [add_add_add_comm,add_add_add_comm (inversionBit (σ.trans τ) i j),
      inversion_pair,inversion_pair,inversion_pair,Equiv.trans_apply,Equiv.trans_apply]
    generalize prior i j = a
    generalize prior (σ i) (σ j) = b
    generalize prior (τ (σ i)) (τ (σ j)) = c
    revert a b c
    decide
  have vanish : ∑ i, ∑ j, F i j * u i * u j = 0 := by
    rw [← Fintype.sum_prod_type' (fun i j => F i j * u i * u j)]
    apply sum_involution (fun x _ => Prod.swap x)
    · rintro ⟨i,j⟩ _
      change F i j * u i * u j + F j i * u j * u i = 0
      rw [mul_right_comm (F j i),← add_mul,← add_mul,sym,zero_mul,zero_mul]
    · rintro ⟨i,j⟩ _ hn h
      have : j = i := congrArg Prod.fst h
      subst j
      simp [F,inversionBit,prior] at hn
    · exact fun _ _ => mem_univ _
    · exact fun _ _ => rfl
  have tr : crossing τ v = ∑ i, ∑ j, inversionBit τ (σ i) (σ j) * u i * u j := by
    symm
    apply Fintype.sum_equiv σ
    intro i
    apply Fintype.sum_equiv σ
    intro j
    rw [hv,hv]
  rw [tr]
  simp only [F,add_mul,sum_add_distrib,add_assoc] at vanish
  exact add_right_cancel (vanish.trans (bit_double _).symm)

end PrimeOrder
