module
public import PrimeOrder.Realization

@[expose] public section
noncomputable section
open MonoidAlgebra
namespace PrimeOrder

variable {G : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact p.Prime]

def cycleMap (u : (MonoidAlgebra ℤ G)ˣ) :
    Subgroup.zpowers u →* MonoidAlgebra ℤ G :=
  (Units.coeHom _).comp (Subgroup.zpowers u).subtype

def cyclePoint (u : (MonoidAlgebra ℤ G)ˣ) : Subgroup.zpowers u :=
  ⟨u,Subgroup.mem_zpowers _⟩

local instance cycleComm (u : (MonoidAlgebra ℤ G)ˣ) :
    CommGroup (Subgroup.zpowers u) := IsCyclic.commGroup

theorem unit_trace_pair (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (hd : p ∣ orderOf u) (g : G) (hg : g^p = 1)
    (L : ClassSummand p g (cycleMap u) (cyclePoint u ^ (orderOf u / p))) :
    diagonalTrace g (orderOf u / p) (orderOf u) u.val =
      diagonalTrace g 1 p (u.val ^ (orderOf u / p)) ∧
    (diagonalTrace g 1 p (u.val ^ (orderOf u / p)) = 0 ∨
      diagonalTrace g 1 p (u.val ^ (orderOf u / p)) = centralSize g) := by
  have : Finite (Subgroup.zpowers u) := (orderOf_pos_iff.mp hu).finite_zpowers
  let _ := Fintype.ofFinite (Subgroup.zpowers u)
  have e : orderOf (cyclePoint u) = orderOf u := Subgroup.orderOf_mk _ _
  have he : cycleMap u (cyclePoint u) = u.val := rfl
  have h := class_trace_pair g hg (cycleMap u) (cyclePoint u) (e.symm ▸ hd)
  rw [e,he] at h
  exact h L

theorem fibre_from_summands (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1) (hd : p ∣ orderOf u)
    (h : ∀ g : G, g^p = 1 →
      Nonempty (ClassSummand p g (cycleMap u) (cyclePoint u ^ (orderOf u / p)))) :
    (∀ g : G, fibre g (orderOf u / p) u.val = epsilon g (u.val ^ (orderOf u / p))) ∧
    ∃ a : G, orderOf a = p ∧ selected (u.val ^ (orderOf u / p)) a := by
  exact fibre_from_traces u hu ha p hp.out hd fun g hg =>
    (h g hg).elim (unit_trace_pair u hu hd g hg)

theorem fibres_of_powers (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u)
    (ha : aug u.val = 1)
    (h : ∀ (k : ℕ) (r : ℕ) [Fact r.Prime], r ∣ orderOf (u^k) →
      ∀ g : G, g^r = 1 → Nonempty
        (ClassSummand r g (cycleMap (u^k)) (cyclePoint (u^k) ^ (orderOf (u^k) / r)))) :
    ∀ (k r : ℕ), r.Prime → r ∣ orderOf (u^k) →
      (∀ g : G, fibre g (orderOf (u^k) / r) (u^k).val =
        epsilon g ((u^k).val ^ (orderOf (u^k) / r))) ∧
      ∃ a : G, orderOf a = r ∧ selected ((u^k).val ^ (orderOf (u^k) / r)) a := by
  intro k r hr hd
  have : Fact r.Prime := ⟨hr⟩
  exact fibre_from_summands (u^k) (Nat.pos_of_dvd_of_pos (orderOf_pow_dvd k) hu)
    (by rw [Units.val_pow_eq_pow_val,aug_pow,ha,one_pow]) hd (h k r hd)

theorem prime_from_summands (u : (MonoidAlgebra ℤ G)ˣ) (hu : orderOf u = p)
    (ha : aug u.val = 1)
    (h : ∀ w : (MonoidAlgebra ℤ G)ˣ, orderOf w = p → aug w.val = 1 →
      ∀ g : G, orderOf g = p → Nonempty (ClassSummand p g (cycleMap w) (cyclePoint w))) :
    ∃ a : G, orderOf a = p ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) := by
  have hh : (orderOf u).Prime := hu.symm ▸ hp.out
  rw [← hu]
  apply prime_from_diagonal u hh ha
  intro w hw hw' g hg
  have ho := hw.trans hu
  have he := hg.trans hu
  obtain ⟨L⟩ := h w ho hw' g he
  have a := unit_trace_pair (p := p) w (ho.symm ▸ hp.out.pos) (dvd_of_eq ho.symm) g
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq he))
  rw [ho,Nat.div_self hp.out.pos,pow_one,pow_one] at a
  rw [hu]
  exact (a L).2

end PrimeOrder
