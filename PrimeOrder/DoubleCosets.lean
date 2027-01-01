module
public import PrimeOrder.OrbitSum

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Finset MulAction
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [Fintype G] [CommGroup T] [Fintype T]
    {p : ℕ} [Fact p.Prime] {C D : Subgroup G}
    {M : Lat ℤ_[p] (G × T)} {N : Lat ℤ_[p] (C × T)} {P : Lat ℤ_[p] (D × T)}
    {i : N.V →ₗ[ℤ_[p]] M.V} {j : M.V →ₗ[ℤ_[p]] P.V}

def cosetContribution {i : N.V →ₗ[ℤ_[p]] M.V} {j : M.V →ₗ[ℤ_[p]] P.V}
    (_hi : intertwines N (subgroupAction M C) i) (_hj : intertwines (subgroupAction M D) P j)
    (q : G ⧸ C) : (invariants N).V →ₗ[ℤ_[p]] P.V :=
  j.comp (cosetTerm M (N := N) i q)

omit [Fintype G] [Fintype T] in
theorem contribution_eqv (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j) (g : D) (q : G ⧸ C) (x : (invariants N).V) :
    cosetContribution hi hj (g • q) x = P.ρ (g,1) (cosetContribution hi hj q x) := by
  change j (cosetTerm M (N := N) i (g.val • q) x) = _
  rw [coset_term_translate hi]
  exact hj (g,1) _

/-- A stabilizer norm test for a contribution from one double coset. -/
def orbitNorm (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j) (q : G ⧸ C) : Prop :=
  stabilizerNorm (invariants N) P (stabilizer D q) (cosetContribution hi hj q)

omit [Fintype T] in
theorem contribution_sum (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j) (x : (invariants N).V) :
    ∑ q, cosetContribution hi hj q x = (projectFixed hj (transferFixed hi x)).val := by
  change (∑ q, j (cosetTerm M (N := N) i q x)) =
    j ((∑ q, cosetTerm M (N := N) i q) x)
  rw [LinearMap.sum_apply,map_sum]

set_option maxHeartbeats 300000

theorem orthogonal_transfer (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j) (h : ∀ q, orbitNorm hi hj q) :
    factors ((groupMap (project_fixed_eqv hj)).comp (groupMap (transfer_fixed_eqv hi))) := by
  obtain ⟨L,hL⟩ := orbit_factor (X := invariants N) (Y := P) (cosetContribution hi hj)
    (contribution_eqv hi hj) h
  have he := eqv_comp (project_fixed_eqv hj) (transfer_fixed_eqv hi)
  refine norm_factor he L (fun x => Subtype.ext ?_)
  rw [Submodule.coe_sum]
  exact (hL x).trans (contribution_sum hi hj x)

theorem retract_transfer {b : M.V →ₗ[ℤ_[p]] N.V} (hi : intertwines N (subgroupAction M C) i)
    (hb : intertwines (subgroupAction M C) N b) (e : ∀ x, b (i x) = x)
    (h : ∀ q : G ⧸ C, q ≠ (↑(1:G) : G ⧸ C) → orbitNorm hi hb q) :
    factors (LinearMap.id - (groupMap (project_fixed_eqv hb)).comp
      (groupMap (transfer_fixed_eqv hi))) := by
  let o : G ⧸ C := ↑(1:G)
  let F := cosetContribution hi hb
  let A (q : G ⧸ C) := if q = o then 0 else F q
  have eo (g : C) : g • o = o := by
    change ((↑(g.val * 1) : G ⧸ C)) = ↑(1:G)
    rw [QuotientGroup.eq,mul_one,mul_one]
    exact C.inv_mem g.property
  have ef (g : C) (q : G ⧸ C) (x : (invariants N).V) :
      A (g • q) x = N.ρ (g,1) (A q x) := by
    have eq : g • q = o ↔ q = o := by
      conv => lhs; rhs; rw [← eo g]
      exact (MulAction.injective g).eq_iff
    unfold A
    by_cases hq : q = o
    · rw [ite_eq_left hq,ite_eq_left (eq.mpr hq),LinearMap.zero_apply,map_zero]
    · rw [ite_eq_right hq,ite_eq_right (mt eq.mp hq)]
      exact contribution_eqv hi hb _ _ _
  have en (q) : stabilizerNorm (invariants N) N (stabilizer C q) (A q) := by
    by_cases hq : q = o
    · rw [show A q = 0 from ite_eq_left hq]; exact stab_zero _
    · rw [show A q = F q from ite_eq_right hq]
      exact h q hq
  obtain ⟨L,hL⟩ := orbit_factor (X := invariants N) (Y := N) A ef en
  have he := eqv_sub (eqv_one (invariants N)) (eqv_comp (project_fixed_eqv hb) (transfer_fixed_eqv hi))
  refine norm_factor he (-L) (fun x => Subtype.ext ?_)
  rw [Submodule.coe_sum]
  have hh (q) : A q x = F q x - if q = o then x.val else 0 := by
    by_cases hq : q = o
    · subst q
      have h0 : F o x = x.val := by
        change b (cosetTerm M (N := N) i (↑(1:G)) x) = _
        rw [coset_term_mk hi,show ((1:G),(1:T)) = 1 from rfl,map_one,Module.End.one_apply,e]
      simp [A,h0]
    · simp [A,hq]
  have ht := hL x
  simp only [hh,sum_sub_distrib,F,contribution_sum hi hb] at ht
  rw [sum_ite_eq',ite_eq_left (mem_univ _)] at ht
  change (∑ t : T, N.ρ (1,t) ((-L) ((invariants N).ρ t⁻¹ x)).val) =
    x.val - (projectFixed hb (transferFixed hi x)).val
  simp only [LinearMap.neg_apply,Submodule.coe_neg,map_neg,sum_neg_distrib,ht,neg_sub]

end PrimeOrder
