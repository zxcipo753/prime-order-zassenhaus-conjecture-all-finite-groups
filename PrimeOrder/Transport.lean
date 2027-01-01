module
public import PrimeOrder.DoubleCosets

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Finset MulAction
open scoped Classical
namespace PrimeOrder

variable {G T : Type} [Group G] [CommGroup T] [Fintype T]
    {p : ℕ} [Fact p.Prime] {C D : Subgroup G}
    {M : Lat ℤ_[p] (G × T)} {N : Lat ℤ_[p] (C × T)} {P : Lat ℤ_[p] (D × T)}
    {i : N.V →ₗ[ℤ_[p]] M.V} {j : M.V →ₗ[ℤ_[p]] P.V}

def transportSub (C D : Subgroup G) (a : G) : stabilizer D (a : G ⧸ C) →* C where
  toFun d := ⟨a⁻¹*d.val.val*a,by
    have eq : ((d.val.val * a : G) : G ⧸ C) = ↑a := d.property
    rw [mul_assoc]
    exact QuotientGroup.eq.mp eq.symm⟩
  map_one' := by apply Subtype.ext; change a⁻¹*1*a = 1; simp
  map_mul' d e := by
    apply Subtype.ext
    change a⁻¹*(d.val.val*e.val.val)*a = (a⁻¹*d.val.val*a)*(a⁻¹*e.val.val*a)
    group

abbrev transported (N : Lat ℤ_[p] (C × T)) (D : Subgroup G) (a : G) :=
  resLat N ((transportSub C D a).prodMap (MonoidHom.id T))

def transportedMap {i : N.V →ₗ[ℤ_[p]] M.V} {j : M.V →ₗ[ℤ_[p]] P.V}
    (_hi : intertwines N (subgroupAction M C) i) (_hj : intertwines (subgroupAction M D) P j)
    (a : G) := j.comp ((M.ρ (a,1)).comp i)

omit [Fintype T] in
theorem transport_equivariant (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j) (a : G) :
    intertwines (transported N D a) (subgroupAction P (stabilizer D (a : G ⧸ C)))
      (transportedMap (M := M) (N := N) (P := P) hi hj a) := by
  rintro ⟨d,t⟩ x
  let c := transportSub C D a d
  have e : i (N.ρ (c,t) x) = M.ρ (c.val,t) (i x) := hi (c,t) _
  change j (M.ρ (a,1) (i (N.ρ (c,t) x))) = P.ρ (d.val,t) (j (M.ρ (a,1) (i x)))
  have u : (a,(1:T)) * (c.val,t) = (d.val.val,t) * (a,1) := by
    change (a*(a⁻¹*d.val.val*a),1*t) = (d.val.val*a,t*1)
    simp [← mul_assoc]
  rw [e,← hj,← Module.End.mul_apply,← map_mul,u,map_mul,Module.End.mul_apply]
  rfl

set_option maxHeartbeats 600000 in
theorem orbit_of_factor [Fintype G] (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j) (a : G)
    (h : factors (groupMap (transport_equivariant hi hj a))) :
    orbitNorm hi hj (a : G ⧸ C) := by
  obtain ⟨F,hF⟩ := factor_norm _ h
  let K := stabilizer D (a : G ⧸ C)
  refine ⟨F.comp (fixedSpace (N.ρ.comp (MonoidHom.inl C T))).subtype,fun x => ?_⟩
  have hv (k : K) (t : T) :
      (transported N D a).ρ (k,t)⁻¹ x.val = ((invariants N).ρ t⁻¹ x).val := by
    let c := transportSub C D a k⁻¹
    change N.ρ (c,t⁻¹) x.val = N.ρ (1,t⁻¹) x.val
    rw [show (c,t⁻¹) = (1,t⁻¹)*(c,1) from by simp,map_mul,Module.End.mul_apply]
    exact congrArg _ (x.property c)
  have e := hF x.val
  rw [Fintype.sum_prod_type] at e
  simp only [hv] at e
  unfold cosetContribution
  rw [comp_apply,coset_term_mk hi]
  refine Eq.trans ?_ e
  congr 2
  exact Subsingleton.elim _ _

variable [Fintype G]

theorem transfer_retraction {b : M.V →ₗ[ℤ_[p]] N.V}
    (hi : intertwines N (subgroupAction M C) i)
    (hb : intertwines (subgroupAction M C) N b) (e : ∀ x, b (i x) = x)
    (h : ∀ a : G, a ∉ C → factors (groupMap (transport_equivariant hi hb a))) :
    factors (LinearMap.id - (groupMap (project_fixed_eqv hb)).comp
      (groupMap (transfer_fixed_eqv hi))) := by
  apply retract_transfer hi hb e
  intro q hq
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  apply orbit_of_factor hi hb a
  apply h a
  intro ha
  exact hq (QuotientGroup.eq.mpr (by rw [mul_one]; exact C.inv_mem ha))

theorem transfer_orthogonality (hi : intertwines N (subgroupAction M C) i)
    (hj : intertwines (subgroupAction M D) P j)
    (h : ∀ a : G, factors (groupMap (transport_equivariant hi hj a))) :
    factors ((groupMap (project_fixed_eqv hj)).comp (groupMap (transfer_fixed_eqv hi))) := by
  apply orthogonal_transfer hi hj
  intro q
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  exact orbit_of_factor hi hj a (h a)

end PrimeOrder
