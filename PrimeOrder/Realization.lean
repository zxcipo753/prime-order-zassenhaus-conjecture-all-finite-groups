module
public import PrimeOrder.Centralizer

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Representation
open scoped Classical
namespace PrimeOrder

universe u

variable {T C : Type*} [CommGroup T] [Group C] {p : ℕ} [Fact p.Prime]
  {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

def fixedRep (ν : Representation ℤ_[p] (C × T) V) :
    Representation ℤ_[p] T (fixedSpace (ν.comp (MonoidHom.inl C T))) where
  toFun x := fixedAction (ν.comp (MonoidHom.inl C T)) (ν (1,x)) (commute_factors ν x)
  map_one' := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change ν 1 y.val = y.val
    rw [map_one]; rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ν (1,x*y) z.val = (ν (1,x) * ν (1,y)) z.val
    rw [← map_mul]; simp

variable [Fintype T]

theorem trivial_retract_trace [Module.Finite ℤ_[p] V] [Module.Free ℤ_[p] V]
    (r : Representation ℤ_[p] T V)
    (A : r.asModule →ₗ[MonoidAlgebra ℤ_[p] T] (trivial ℤ_[p] T ℤ_[p]).asModule)
    (B : (trivial ℤ_[p] T ℤ_[p]).asModule →ₗ[MonoidAlgebra ℤ_[p] T] r.asModule)
    (h : factors (LinearMap.id - B.comp A)) :
    (∀ g : T, p ∣ orderOf g → trace ℤ_[p] V (r g) = 0) ∨
    (∀ g : T, p ∣ orderOf g → trace ℤ_[p] V (r g) = 1) := by
  let S := MonoidAlgebra ℤ_[p] T
  let t := trivial ℤ_[p] T ℤ_[p]
  let _ : Module S ℤ_[p] := inferInstanceAs (Module S t.asModule)
  have : IsScalarTower ℤ_[p] S ℤ_[p] := inferInstanceAs (IsScalarTower ℤ_[p] S t.asModule)
  have ht (g : T) (x : ℤ_[p]) : of ℤ_[p] T g • x = x := (t.asModuleEquiv_symm_map_rho g x).symm
  have hf : Module.Free ℤ_[p] r.asModule := Module.Free.of_equiv r.asModuleEquiv.symm
  obtain ⟨i,hi⟩ := h
  let j := Finsupp.linearCombination S (_root_.id : r.asModule → r.asModule)
  have hu := uniform_trace (T := T) (p := p) (V := r.asModule) ht A B i j hi
  have he (g : T) : trace ℤ_[p] V (r g) = trace ℤ_[p] r.asModule (act ℤ_[p] T r.asModule g).val := by
    rw [← trace_conj' _ r.asModuleEquiv]
    congr 1
    apply LinearMap.ext
    intro x
    change r g x = r.asModuleEquiv (of ℤ_[p] T g • r.asModuleEquiv.symm x)
    rw [asModuleEquiv_map_smul,asAlgebraHom_of,LinearEquiv.apply_symm_apply]
  exact hu.imp (fun a g h => (he g).trans (a g h)) (fun a g h => (he g).trans (a g h))

variable {G : Type u} [Group G]

structure ClassSummand (p : ℕ) [Fact p.Prime] (g : G) (f : T →* MonoidAlgebra ℤ G) (τ : T) where
  N : Type u
  P : Type u
  [addN : AddCommGroup N]
  [addP : AddCommGroup P]
  [modN : Module ℤ_[p] N]
  [modP : Module ℤ_[p] P]
  [freeN : Module.Free ℤ_[p] N]
  [freeP : Module.Free ℤ_[p] P]
  [finN : Module.Finite ℤ_[p] N]
  [finP : Module.Finite ℤ_[p] P]
  ν : Representation ℤ_[p] (centralGroup g × T) N
  π : Representation ℤ_[p] (centralGroup g × T) P
  split : MonoidAlgebra ℤ_[p] G ≃ₗ[ℤ_[p]] N × P
  equivariant : ∀ z y, split (padicAction p g f z y) = (ν z (split y).1,π z (split y).2)
  onDiagonal : projectiveRestriction π (Subgroup.zpowers (inversePoint g,τ))
  offDiagonal : ∀ z, (inversePoint g,τ) ∉ Subgroup.zpowers z → projectiveRestriction ν (Subgroup.zpowers z)
  A : (fixedRep ν).asModule →ₗ[MonoidAlgebra ℤ_[p] T] (trivial ℤ_[p] T ℤ_[p]).asModule
  B : (trivial ℤ_[p] T ℤ_[p]).asModule →ₗ[MonoidAlgebra ℤ_[p] T] (fixedRep ν).asModule
  retract : factors (LinearMap.id - B.comp A)

attribute [instance] ClassSummand.addN ClassSummand.addP ClassSummand.modN ClassSummand.modP
  ClassSummand.freeN ClassSummand.freeP ClassSummand.finN ClassSummand.finP

variable [Fintype G]

theorem class_trace_pair (g : G) (hg : g^p = 1) (f : T →* MonoidAlgebra ℤ G)
    (t : T) (hd : p ∣ orderOf t)
    (L : ClassSummand p g f (t^(orderOf t / p))) :
    diagonalTrace g (orderOf t / p) (orderOf t) (f t) =
      diagonalTrace g 1 p ((f t) ^ (orderOf t / p)) ∧
    (diagonalTrace g 1 p ((f t) ^ (orderOf t / p)) = 0 ∨
      diagonalTrace g 1 p ((f t) ^ (orderOf t / p)) = centralSize g) := by
  let m := orderOf t / p
  let τ := t^m
  have ht : orderOf τ = p := orderOf_pow_orderOf_div (orderOf_pos t).ne' hd
  have hq : orderOf (inversePoint g,τ) = p := by
    rw [Prod.orderOf]; dsimp only
    rw [ht]
    have h : inversePoint g ^ p = 1 := by
      apply Subtype.ext
      change (g⁻¹)^p = 1
      rw [inv_pow,hg,inv_one]
    exact Nat.dvd_antisymm (Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one h) dvd_rfl)
      (Nat.dvd_lcm_right _ _)
  have he (x : T) (k : ℕ) (hx : p ∣ orderOf x) (hk : x^k = τ) :
      (diagonalTrace g k (orderOf x) (f x) : ℤ_[p]) =
      (centralSize g : ℤ_[p]) * trace ℤ_[p] _ (fixedRep L.ν x) := by
    rw [← diagonal_padic,hk,← central_card]
    exact selected_trace _ L.ν L.π L.split L.equivariant _ hq L.onDiagonal L.offDiagonal x hx
  have h₁ := he t m hd rfl
  have h₂ := he τ 1 (dvd_of_eq ht.symm) (pow_one _)
  rw [ht,show f τ = (f t)^m from map_pow f t m] at h₂
  have hu := trivial_retract_trace (fixedRep L.ν) L.A L.B L.retract
  constructor
  · apply Int.cast_injective (α := ℤ_[p])
    rw [h₁,h₂]
    rcases hu with h|h <;> rw [h t hd,h τ (dvd_of_eq ht.symm)]
  · rcases hu with h|h
    · left
      apply Int.cast_injective (α := ℤ_[p])
      rw [h₂,h τ (dvd_of_eq ht.symm),mul_zero,Int.cast_zero]
    · right
      apply Int.cast_injective (α := ℤ_[p])
      rw [h₂,h τ (dvd_of_eq ht.symm),mul_one,Int.cast_natCast]

end PrimeOrder
