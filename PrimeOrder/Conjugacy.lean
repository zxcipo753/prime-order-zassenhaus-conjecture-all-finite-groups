module
public import PrimeOrder.Characters
public import PrimeOrder.Rows
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section
noncomputable section

open MonoidAlgebra Representation
namespace PrimeOrder
variable {G T : Type*} [Group G] [Group T] [IsCyclic T]

def rationalize : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G :=
  mapRingHom G (Int.castRingHom ℚ)

def doubleAction (f : T →* MonoidAlgebra ℚ G) :
    Representation ℚ (G × T) (MonoidAlgebra ℚ G) where
  toFun a := LinearMap.mulLeftRight ℚ (of ℚ G a.1, f a.2)
  map_one' := by
    apply LinearMap.ext
    intro x
    change of ℚ G 1 * x * f 1 = x
    rw [map_one, map_one, one_mul, mul_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    have eq : a.2 * b.2 = b.2 * a.2 := by
      let _ : CommGroup T := IsCyclic.commGroup
      exact mul_comm a.2 b.2
    change of ℚ G (a.1*b.1) * x * f (a.2*b.2) =
      of ℚ G a.1 * (of ℚ G b.1 * x * f b.2) * f a.2
    rw [eq,map_mul,map_mul]
    simp only [mul_assoc]

theorem right_multiplier {f g : T →* MonoidAlgebra ℚ G}
    (e : (doubleAction f).Equiv (doubleAction g)) (y : MonoidAlgebra ℚ G) :
    e y = y * e 1 := by
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    have he := e.toIntertwiningMap.isIntertwining _ _ (a,1) 1
    change e (of ℚ G a * 1 * f 1) = of ℚ G a * e 1 * g 1 at he
    rwa [map_one f, map_one g, mul_one, mul_one, mul_one] at he
  | add y z hy hz => rw [map_add, hy, hz, add_mul]
  | smul r y hy => rw [map_smul, hy, smul_mul_assoc]

theorem multiplier_unit {f g : T →* MonoidAlgebra ℚ G}
    (e : (doubleAction f).Equiv (doubleAction g)) :
    ∃ X : (MonoidAlgebra ℚ G)ˣ, ∀ t : T, f t * ↑X = ↑X * g t := by
  have h₁ := right_multiplier e.symm (e 1)
  have h₂ := right_multiplier e (e.symm 1)
  rw [e.symm_apply_apply] at h₁
  rw [e.apply_symm_apply] at h₂
  refine ⟨⟨e 1,e.symm 1,h₁.symm,h₂.symm⟩,fun t => ?_⟩
  have ht := e.toIntertwiningMap.isIntertwining _ _ (1,t) 1
  change e (of ℚ G 1 * 1 * f t) = of ℚ G 1 * e 1 * g t at ht
  rw [map_one, one_mul, one_mul, one_mul, right_multiplier e (f t)] at ht
  exact ht

variable [Fintype G]

theorem epsilon_rat (s : G) (w : MonoidAlgebra ℤ G) :
    epsilon s (rationalize w) = (epsilon s w : ℤ) := by
  simp [epsilon, rationalize, coeff_mapRingHom]

theorem double_character [Fintype T] (f g : T →* MonoidAlgebra ℚ G)
    (h : ∀ t s, epsilon s (f t) = epsilon s (g t)) :
    (doubleAction f).character = (doubleAction g).character := by
  funext a
  change LinearMap.trace ℚ _ (LinearMap.mulLeftRight ℚ (of ℚ G a.1, f a.2)) =
    LinearMap.trace ℚ _ (LinearMap.mulLeftRight ℚ (of ℚ G a.1, g a.2))
  have e (w : MonoidAlgebra ℚ G) :
      LinearMap.mulLeftRight ℚ (of ℚ G a.1, w) = action a.1⁻¹ w := by rw [action, inv_inv]
  rw [e, e, trace_action, trace_action, h]

theorem rational_conjugacy (u : (MonoidAlgebra ℤ G)ˣ) (a : G)
    (hu : 0 < orderOf u) (h : ∀ j : ℤ, selected (↑(u^j) : MonoidAlgebra ℤ G) (a^j)) :
    ∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a := by
  classical
  let t := (u,a)
  have ht : IsOfFinOrder t := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨orderOf u * orderOf a, Nat.mul_pos hu (orderOf_pos _), ?_⟩
    apply Prod.ext
    · change u ^ (orderOf u * orderOf a) = 1
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    · change a ^ (orderOf u * orderOf a) = 1
      rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  let C := Subgroup.zpowers t
  have : Finite C := ht.finite_zpowers
  let _ := Fintype.ofFinite C
  let f : C →* MonoidAlgebra ℚ G :=
    { toFun := fun x => rationalize x.val.1.val
      map_one' := map_one rationalize
      map_mul' := fun x y => map_mul rationalize _ _ }
  let g : C →* MonoidAlgebra ℚ G := (of ℚ G).comp ((MonoidHom.snd _ _).comp C.subtype)
  have he (x : C) (s : G) : epsilon s (f x) = epsilon s (g x) := by
    change epsilon s (rationalize x.val.1.val) = epsilon s (of ℚ G x.val.2)
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp x.property
    rw [← hj]
    change epsilon s (rationalize (u^j).val) = epsilon s (of ℚ G (a^j))
    have heq : rationalize (single (a^j) 1) = of ℚ G (a^j) := by
      rw [rationalize, mapRingHom_single, map_one, of_apply]
    rw [← heq, epsilon_rat, epsilon_rat, epsilon_single, h j s]
  obtain ⟨e⟩ := character_isomorphism (double_character f g he)
  obtain ⟨X,hX⟩ := multiplier_unit e
  exact ⟨X,hX ⟨t,Subgroup.mem_zpowers _⟩⟩

theorem integer_powers (u : (MonoidAlgebra ℤ G)ˣ) (a : G)
    (hu : 0 < orderOf u) (ha : orderOf a = orderOf u)
    (h : selected (↑u : MonoidAlgebra ℤ G) a)
    (hb : ∀ k : ℕ, ∀ s, epsilon s ((↑u : MonoidAlgebra ℤ G)^k) = 0 ∨
      epsilon s ((↑u : MonoidAlgebra ℤ G)^k) = 1) (j : ℤ) :
    selected (↑(u^j) : MonoidAlgebra ℤ G) (a^j) := by
  have e := Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_ne_zero.mpr hu.ne'))
  rw [← zpow_mod_orderOf u, ← zpow_mod_orderOf a, ha, ← e, zpow_natCast, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact compatible_powers _ _ h hb _

theorem prime_from_rows (u : (MonoidAlgebra ℤ G)ˣ) (hp : (orderOf u).Prime)
    (ha : aug (↑u : MonoidAlgebra ℤ G) = 1)
    (hb : ∀ k : ℕ, ∀ s, epsilon s ((↑u : MonoidAlgebra ℤ G)^k) = 0 ∨
      epsilon s ((↑u : MonoidAlgebra ℤ G)^k) = 1) :
    ∃ a : G, orderOf a = orderOf u ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      ∀ j : ℤ, selected (↑(u^j) : MonoidAlgebra ℤ G) (a^j) := by
  obtain ⟨a,h⟩ := select_class (by simpa only [pow_one] using hb 1) ha
  have he := h a
  rw [ite_eq_left ((in_class _ _).mpr (IsConj.refl _))] at he
  have ho : orderOf a = orderOf u := by
    have hd : orderOf a ∣ orderOf u := by
      by_contra hn
      exact zero_ne_one (((corollary4 u hp.pos).1 a hn).symm.trans he)
    rcases (Nat.dvd_prime hp).mp hd with e|e
    · have h1 := orderOf_eq_one_iff.mp e
      subst a
      have eq : classSet (1 : G) = {1} := by
        ext x
        simp [in_class, isConj_iff, eq_comm]
      simp [epsilon, eq, berman_higman u hp.one_lt ha] at he
    · exact e
  have hj := integer_powers u a hp.pos ho h hb
  exact ⟨a,ho,rational_conjugacy u a hp.pos hj,hj⟩

end PrimeOrder
