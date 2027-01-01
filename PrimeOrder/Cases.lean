module
public import PrimeOrder.Fibres

@[expose] public section
noncomputable section
open MonoidAlgebra Finset
open scoped Classical

namespace PrimeOrder
variable {G : Type*} [Group G] [Fintype G]

theorem prime_support (w : (MonoidAlgebra ℤ G)ˣ) (hp : (orderOf w).Prime)
    (ha : aug w.val = 1) {s : G} (hs : epsilon s w.val ≠ 0) : orderOf s = orderOf w := by
  have hd : orderOf s ∣ orderOf w := by
    by_contra hn
    exact hs ((corollary4 w hp.pos).1 s hn)
  apply ((Nat.dvd_prime hp).mp hd).resolve_left
  intro h
  rw [orderOf_eq_one_iff.mp h] at hs
  have eq : classSet (1 : G) = {1} := by
    ext x
    simp [in_class, isConj_iff, eq_comm]
  exact hs (by simp [epsilon,eq,berman_higman w hp.one_lt ha])

theorem prime_rows (u : (MonoidAlgebra ℤ G)ˣ) (hp : (orderOf u).Prime)
    (ha : aug u.val = 1)
    (h : ∀ w : (MonoidAlgebra ℤ G)ˣ, orderOf w = orderOf u → aug w.val = 1 →
      ∀ s : G, orderOf s = orderOf u → epsilon s w.val ≠ 0 → epsilon s w.val = 1)
    (k : ℕ) (s : G) : epsilon s (u.val^k) = 0 ∨ epsilon s (u.val^k) = 1 := by
  have hd : orderOf (u^k) ∣ orderOf u := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow])
  rw [← Units.val_pow_eq_pow_val]
  rcases (Nat.dvd_prime hp).mp hd with e|e
  · rw [orderOf_eq_one_iff.mp e]
    change epsilon s (single (1 : G) (1 : ℤ)) = 0 ∨ epsilon s (single (1 : G) (1 : ℤ)) = 1
    rw [epsilon_single]
    split <;> simp
  · have he : aug (u^k).val = 1 := by rw [Units.val_pow_eq_pow_val,aug_pow,ha,one_pow]
    refine or_iff_not_imp_left.mpr fun hn => h _ e he _ ?_ hn
    exact (prime_support _ (e.symm ▸ hp) he hn).trans e

theorem prime_from_diagonal (u : (MonoidAlgebra ℤ G)ˣ) (hp : (orderOf u).Prime)
    (ha : aug u.val = 1)
    (ht : ∀ w : (MonoidAlgebra ℤ G)ˣ, orderOf w = orderOf u → aug w.val = 1 →
      ∀ g : G, orderOf g = orderOf u →
      diagonalTrace g 1 (orderOf u) w.val = 0 ∨
      diagonalTrace g 1 (orderOf u) w.val = centralSize g) :
    ∃ a : G, orderOf a = orderOf u ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) := by
  apply prime_from_rows u hp ha
  apply prime_rows u hp ha
  intro w hw hw' g hg hn
  have ht' := ht w hw hw' g hg
  have hv : w.val ^ orderOf u = 1 := by
    rw [← hw, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  have he : fibre g 1 w.val = epsilon g w.val := by simp [fibre,epsilon]
  rw [diagonal_fibre _ _ hp.pos _ hv, he] at ht'
  have hc := Int.natCast_ne_zero.mpr (centralSize_pos g).ne'
  exact mul_left_cancel₀ hc ((ht'.resolve_left (mul_ne_zero hc hn)).trans (mul_one _).symm)

theorem one_prime_class (u : (MonoidAlgebra ℤ G)ˣ) (hp : (orderOf u).Prime)
    (ha : aug u.val = 1)
    (h : ∀ a b : G, orderOf a = orderOf u → orderOf b = orderOf u → IsConj a b) :
    ∃ a : G, orderOf a = orderOf u ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) := by
  apply prime_from_rows u hp ha
  apply prime_rows u hp ha
  intro w hw hw' s hs _
  let _ : Fintype (ConjClasses G) := Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective
  have ht := (sum_mass w.val).trans hw'
  rw [sum_eq_single_of_mem (ConjClasses.mk s) (mem_univ _), mass_mk] at ht
  · exact ht
  · intro C _ hC
    by_contra hn
    have hr := (prime_support w (hw.symm ▸ hp) hw' (s := rep C) hn).trans hw
    exact hC ((rep_spec C).symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr (h _ _ hr hs)))

theorem central_torsion (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1)
    (hc : ∀ g : G, Commute u.val (of ℤ G g)) : ∃ a : G, u.val = of ℤ G a := by
  obtain ⟨a,h⟩ : ∃ a, u.val.coeff a ≠ 0 := by
    by_contra! h
    simp [aug,h] at ha
  let w := u.val * of ℤ G a⁻¹
  have hw : w ^ (orderOf u * orderOf a) = 1 := by
    unfold w
    rw [(hc _).mul_pow, pow_mul, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      mul_comm, pow_mul (of ℤ G a⁻¹), ← map_pow, inv_pow, pow_orderOf_eq_one, inv_one, map_one]
    simp
  have h1 : w.coeff 1 = u.val.coeff a := by simp [w]
  have h2 : aug w = 1 := by
    have he := Equiv.sum_comp (Equiv.mulRight a) u.val.coeff
    unfold w aug
    simp only [of_apply, coeff_mul_single_apply, mul_one, inv_inv]
    exact he.trans ha
  have hd := Nat.mul_pos hu (orderOf_pos a)
  have e : w = 1 := by
    by_cases hpos : 1 ≤ w.coeff 1
    · exact positive_identity w hd hw hpos
    have hn : (-w)^(2 * (orderOf u * orderOf a)) = 1 := by
      rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2, pow_mul, hw, one_pow]
    have he := positive_identity _ (by omega) hn (by rw [coeff_neg, Finsupp.neg_apply]; omega)
    have ht := congrArg aug he
    rw [aug_one, show aug (-w) = -aug w by simp [aug],h2] at ht
    omega
  exact ⟨a, by
    calc
      _ = w * of ℤ G a := by unfold w; rw [mul_assoc, ← map_mul, inv_mul_cancel,map_one,mul_one]
      _ = _ := by rw [e, one_mul]⟩

theorem central_case (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1) (hc : ∀ g : G, Commute u.val (of ℤ G g)) :
    ∃ a : G, orderOf a = orderOf u ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      (∀ j : ℤ, selected (u^j).val (a^j)) ∧
      ∀ k : ℕ, (∀ s, fibre s k u.val = epsilon s (u.val^k)) ∧ selected (u.val^k) (a^k) := by
  obtain ⟨a,he⟩ := central_torsion u hu ha hc
  have ho : orderOf a = orderOf u := by
    rw [← orderOf_units (y := u), he, orderOf_injective (of ℤ G) of_injective]
  have hn (k : ℕ) : selected (u.val^k) (a^k) := by
    rw [he, ← map_pow, of_apply]
    exact fun s => epsilon_single s _ 1
  have h := integer_powers u a hu ho (by simpa using hn 1) (by
    intro k s
    rw [hn k s]
    split <;> simp)
  refine ⟨a,ho,⟨1,?_⟩,h,fun k => ⟨fun s => ?_,hn k⟩⟩
  · change rationalize u.val * 1 = 1 * of ℚ G a
    rw [he, mul_one, one_mul, rationalize, of_apply, mapRingHom_single, map_one, of_apply]
  · rw [selected_fibre (a := a) (by simpa using hn 1), hn k s]

end PrimeOrder
