module
public import PrimeOrder.Induction
public import PrimeOrder.Consequences

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {H G T : Type} [Group H] [Group G] [CommGroup T] [Fintype T]
  [Fintype H] [Fintype G] {p : ℕ} [Fact p.Prime]

theorem lemma6 (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (hx : latProj (resLat X r.ker.subtype))
    (hi : indecomposable X.ρ) (Q : Subgroup H) (hc : Q ≤ Subgroup.center H)
    (hq : Nat.card Q = p) (hn : ¬latProj (resLat X Q.subtype)) :
    (∀ f, ∀ hf : intertwines X X f, IsUnit (st (eqv_res hf Q.subtype)) →
      IsUnit (groupMap hf)) ∧
    (∀ K : Subgroup H, Q ≤ K →
      ∀ (n : ℕ) (P A : Loop ℤ_[p] K n), Periods ℤ_[p] (r.comp K.subtype) t ht P →
        ∀ a, ∀ ha : compareAt P A (resLat X K.subtype) a,
          (IsUnit (st (eqv_res (compare_eqv ha) (Q.comap K.subtype).subtype)) →
            IsUnit (st (compare_eqv ha))) ∧
          (st (eqv_res (compare_eqv ha) (Q.comap K.subtype).subtype) = 0 →
            IsNilpotent (st (compare_eqv ha)))) := by
  constructor
  · intro f hf hu
    have e := detect_stable_unit X hi Q hq hn hf hu
    exact (Module.End.isUnit_iff _).mpr ((Module.End.isUnit_iff f).mp e)
  intro K hK n P A hp a ha
  have h : Q ≤ K.subtype.range := by rwa [Subgroup.range_subtype]
  obtain ⟨_,hq',hn'⟩ := surviving K.subtype K.subtype_injective Q hc hq X hn h
  exact comparison_detection K.subtype r t ht X (Q.comap K.subtype) hq'
    (embedding_kernel K.subtype K.subtype_injective r X hx) hi hn'
    (induction_proved p _ _ _ K.subtype K.subtype_injective r t ht X Q hc hq h hi hx hn) hp ha

omit [Fintype G] in
theorem represent_map {U V : Lat ℤ_[p] G}
    (f : U.ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] G] V.ρ.asModule) :
    ∃ u : U.V →ₗ[ℤ_[p]] V.V, ∃ h : intertwines U V u, groupMap h = f := by
  let u := V.ρ.asModuleEquiv.toLinearMap.comp
    ((f.restrictScalars ℤ_[p]).comp U.ρ.asModuleEquiv.symm.toLinearMap)
  have hu : intertwines U V u := by
    intro g x
    simp only [u,LinearMap.comp_apply,restrictScalars_apply,LinearEquiv.coe_coe,
      Representation.asModuleEquiv_symm_map_rho,map_smul,
      Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of]
  exact ⟨u,hu,rfl⟩

theorem lemma8 (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (hx : latProj (resLat X r.ker.subtype))
    (hi : indecomposable X.ρ) (Q : Subgroup H) (hc : Q ≤ Subgroup.center H)
    (hq : Nat.card Q = p) (hn : ¬latProj (resLat X Q.subtype)) :
    (∀ J : Subgroup H, ¬Q ≤ J → latProj (resLat X J.subtype)) ∧
    (∀ (H' K : Type) [Group H'] [Group K] [Fintype H'] [Fintype K]
        (k : K →* H) (l : K →* H'), Function.Injective k → Function.Injective l →
        ∀ s : H' →* T, r.comp k = s.comp l →
        ∀ (Y : Lat ℤ_[p] H') (W : Subgroup H'), W ≤ Subgroup.center H' → Nat.card W = p →
          latProj (resLat Y s.ker.subtype) → indecomposable Y.ρ → ¬latProj (resLat Y W.subtype) →
          (Q ≤ k.range → W ≤ l.range → W.comap l ≠ Q.comap k) →
          ∀ f : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule,
          ∃ (m : ℕ)
            (i : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (Fin m → MonoidAlgebra ℤ_[p] K))
            (j : (Fin m → MonoidAlgebra ℤ_[p] K) →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule),
            ∀ x, j (i x) = f x) := by
  refine ⟨lemma8_restriction r t ht X hx hi Q hc hq hn,?_⟩
  intro H' K _ _ _ _ k l hk hl s e Y W cw hw hy iy ny hne f
  obtain ⟨u,hu,rfl⟩ := represent_map (U := resLat Y l) (V := resLat X k) f
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] (MonoidAlgebra ℤ_[p] K)
    (resLat X k).ρ.asModule
  exact finite_factor (common_factor (induction_proved p) k l hk hl r s e t ht X Y Q W hq hw
    hc cw hne hx hy hi iy hn ny hu)

theorem theorem1 (u : (MonoidAlgebra ℤ G)ˣ) (hu : orderOf u = p) (ha : aug u.val = 1) :
    ∃ a : G, orderOf a = p ∧
      (∃ X : (MonoidAlgebra ℚ G)ˣ, rationalize u.val * X.val = X.val * MonoidAlgebra.of ℚ G a) ∧
      ∀ j : ℤ, selected (u^j).val (a^j) :=
  prime_from_induction (induction_proved p) u hu ha

theorem proposition3 (u : (MonoidAlgebra ℤ G)ˣ) (hu : 0 < orderOf u) (ha : aug u.val = 1) :
    ∀ (k : ℤ) (r : ℕ), r.Prime → r ∣ orderOf (u^k) →
      (∀ g : G, fibre g (orderOf (u^k) / r) (u^k).val =
        epsilon g ((u^k).val ^ (orderOf (u^k) / r))) ∧
      ∃ a : G, orderOf a = r ∧ selected ((u^k).val ^ (orderOf (u^k) / r)) a := by
  intro k r hr
  have : Finite (Subgroup.zpowers u) := (orderOf_pos_iff.mp hu).finite_zpowers
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (show (cyclePoint u)^k ∈ Subgroup.zpowers (cyclePoint u) from ⟨k,rfl⟩)
  have h : u^n = u^k := congrArg Subtype.val hn
  rw [← h]
  exact powers_from_induction (fun r _ => induction_proved r) u hu ha n r hr

end PrimeOrder
