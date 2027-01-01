module
public import PrimeOrder.Descent

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {p : ℕ} [Fact p.Prime] {G H T : Type} [Group G] [Group H] [CommGroup T]
    [Fintype G] [Fintype H] [Fintype T] {n : ℕ}

omit [Fintype H] in
theorem detect_embedded (X : Lat ℤ_[p] H) (hind : indecomposable X.ρ)
    (k : G →* H) (hq : Nat.card G = p) (hn : ¬latProj (resLat X k))
    {a : Module.End ℤ_[p] X.V} (ha : intertwines X X a)
    (hu : IsUnit (st (eqv_res ha k))) : IsUnit a := by
  have cyc := isCyclic_of_prime_card hq
  let _ : CommGroup G := IsCyclic.commGroup
  let V := resLat X k
  have hF : Module.Free ℤ_[p] V.ρ.asModule := Module.Free.of_equiv V.ρ.asModuleEquiv.symm
  let f := groupMap (eqv_res ha k)
  let S := MonoidAlgebra ℤ_[p] G
  let π := Ideal.Quotient.mk (projectiveIdeal S V.ρ.asModule)
  obtain ⟨u,he⟩ := hu
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (I := projectiveIdeal S V.ρ.asModule)
    (↑u⁻¹ : StEnd V)
  have h : π 1 = π (b*f) := by
    change ↑u = π f at he
    rw [map_one,map_mul,← he,show π b = ↑u⁻¹ from hb,Units.inv_mul]
  obtain ⟨i,hi⟩ := stable_eq.mp h
  let ρ : Representation ℤ_[p] H V.ρ.asModule := X.ρ
  have hc : Fintype.card G = p := by rw [← Nat.card_eq_fintype_card,hq]
  obtain ⟨w,hw,_⟩ := detect_automorphism (V := V.ρ.asModule) (U := G) ρ hind hc hn f b
    (fun g => LinearMap.ext (ha g)) i
    (Finsupp.linearCombination S (_root_.id : V.ρ.asModule → V.ρ.asModule)) hi
  exact (Module.End.isUnit_iff _).mpr
    ((Module.End.isUnit_iff _).mp (show IsUnit (f.restrictScalars ℤ_[p]) from ⟨w,hw⟩))

/-- The two restriction formulas needed from tensor induction. The index is
the number of cosets in the ambient group. -/
def normFormulas (k : G →* H) (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (Q : Subgroup G) : Prop :=
  ∀ (l : ℕ) (P A : Loop ℤ_[p] G l), Periods ℤ_[p] (r.comp k) t ht P →
    ∀ a, ∀ ha : compareAt P A (resLat X k) a,
      ∃ (m : ℕ) (B : Loop ℤ_[p] H (2*m+1)) (b : Module.End ℤ_[p] X.V),
        ∃ hb : compareAt (periodicRef ℤ_[p] r t ht m) B X b,
        (∃ c : StEnd (resLat X k), st (eqv_res (compare_eqv hb) k) = st (compare_eqv ha) * c) ∧
        st (eqv_res (eqv_res (compare_eqv hb) k) Q.subtype) =
          st (eqv_res (compare_eqv ha) Q.subtype) ^ k.range.index

omit [Fintype H] in
theorem comparison_detection (k : G →* H) (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (Q : Subgroup G) (hq : Nat.card Q = p)
    (hx : latProj (resLat (resLat X k) (r.comp k).ker.subtype))
    (hind : indecomposable X.ρ) (hn : ¬latProj (resLat (resLat X k) Q.subtype))
    (hN : normFormulas k r t ht X Q)
    {P A : Loop ℤ_[p] G n} (hp : Periods ℤ_[p] (r.comp k) t ht P)
    {a : Module.End ℤ_[p] X.V} (ha : compareAt P A (resLat X k) a) :
    (IsUnit (st (eqv_res (compare_eqv ha) Q.subtype)) → IsUnit (st (compare_eqv ha))) ∧
    (st (eqv_res (compare_eqv ha) Q.subtype) = 0 → IsNilpotent (st (compare_eqv ha))) := by
  let U := resLat X k
  have := st_finite U
  have lift {l : ℕ} {D B : Loop ℤ_[p] G l} (hD : Periods ℤ_[p] (r.comp k) t ht D)
      {b : Module.End ℤ_[p] U.V} (hb : compareAt D B U b)
      (hu : IsUnit (st (eqv_res (compare_eqv hb) Q.subtype))) :
      IsUnit (st (compare_eqv hb)) := by
    obtain ⟨m,C,c,hc,⟨d,hd⟩,he⟩ := hN _ _ _ hD b hb
    have h := detect_embedded X hind (k.comp Q.subtype) hq hn (compare_eqv hc)
      (he.symm ▸ hu.pow k.range.index)
    have h' := st_unit (eqv_res (compare_eqv hc) k) h
    rw [hd] at h'
    exact isUnit_of_mul_isUnit_left h'
  refine ⟨lift hp ha,fun hz => finite_nilpotence _ (fun m hm => ?_)⟩
  obtain ⟨l,D,B,b,hD,hb,he⟩ := compare_complement hp U hx ha m hm
  have hh := periods_projective hD U hx
  have hQ := projective_restrict_ext _ hh Q
  rw [tensor_res] at hQ
  have hu := lift hD hb (by rw [he _ Q.subtype hQ,hz,zero_pow hm.ne',sub_zero]; exact isUnit_one)
  have H := he G (.id G) (by
    have eq (d : ℕ) (E : Loop ℤ_[p] G d) : resExt (.id G) E = E := by
      have e {X Y : Lat ℤ_[p] G} (F : Extension d X Y) : resExt (.id G) F = F := by
        clear E
        induction d generalizing X with
        | zero => rfl
        | succ n ih => simp only [resExt,ih]; rfl
      exact e E
    rw [eq]
    exact hh)
  exact H ▸ hu

theorem stable_intersection (U V : Lat ℤ_[p] G) {P A : Loop ℤ_[p] G n}
    (hP : allProj (tensorExt V P)) {a : Module.End ℤ_[p] U.V} {b : Module.End ℤ_[p] V.V}
    (ha : compareAt P A U a) (hb : compareAt P A V b)
    (hn : IsNilpotent (st (compare_eqv ha))) (hu : IsUnit (st (compare_eqv hb)))
    {f : V.V →ₗ[ℤ_[p]] U.V} (hf : intertwines V U f) :
    ∃ (m : ℕ) (i : V.ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] G] (Fin m → MonoidAlgebra ℤ_[p] G))
      (j : (Fin m → MonoidAlgebra ℤ_[p] G) →ₗ[MonoidAlgebra ℤ_[p] G] U.ρ.asModule),
      ∀ x, j (i x) = groupMap hf x := by
  let S := MonoidAlgebra ℤ_[p] G
  let π := Ideal.Quotient.mk (projectiveIdeal S V.ρ.asModule)
  let α := groupMap (compare_eqv ha)
  let β := groupMap (compare_eqv hb)
  obtain ⟨m,hm⟩ := hn
  obtain ⟨u,eu⟩ := hu
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (I := projectiveIdeal S V.ρ.asModule)
    (↑u⁻¹ : StEnd V)
  have he : π 1 = π (β*c) := by
    change ↑u = π β at eu
    rw [map_one,map_mul,← eu,show π c = ↑u⁻¹ from hc,Units.mul_inv]
  have ht := compare_natural hP hb ha hf
  have H : factors ((groupMap hf).comp β - α.comp (groupMap hf)) :=
    through_factors (eqv_sub (eqv_comp hf (compare_eqv hb)) (eqv_comp (compare_eqv ha) hf)) ht
  have hα : factors (α^m) := by
    change α^m ∈ projectiveIdeal S U.ρ.asModule
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_pow]
    exact hm
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] S U.ρ.asModule
  exact finite_factor (stable_separation _ α β c ⟨m,hα⟩ (stable_eq.mp he) H)

variable {H' : Type} [Group H']

omit [Fintype H] in
theorem disjoint_comparisons
    (k : G →* H) (l : G →* H') (r : H →* T) (s : H' →* T) (he : r.comp k = s.comp l)
    (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (Y : Lat ℤ_[p] H') (Q W : Subgroup G)
    (hq : Nat.card Q = p) (hw : Nat.card W = p) (hc : W ≤ Subgroup.center G) (hne : W ≠ Q)
    (hx : latProj (resLat (resLat X k) (r.comp k).ker.subtype))
    (hy : latProj (resLat (resLat Y l) (s.comp l).ker.subtype))
    (ix : indecomposable X.ρ) (iy : indecomposable Y.ρ)
    (nx : ¬latProj (resLat (resLat X k) Q.subtype))
    (ny : ¬latProj (resLat (resLat Y l) W.subtype))
    (hX : normFormulas k r t ht X Q) (hY : normFormulas l s t ht Y W)
    {f : Y.V →ₗ[ℤ_[p]] X.V} (hf : intertwines (resLat Y l) (resLat X k) f) :
    ∃ (m : ℕ) (i : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] G] (Fin m → MonoidAlgebra ℤ_[p] G))
      (j : (Fin m → MonoidAlgebra ℤ_[p] G) →ₗ[MonoidAlgebra ℤ_[p] G] (resLat X k).ρ.asModule),
      ∀ x, j (i x) = groupMap hf x := by
  have hd : Disjoint W Q := by
    rw [disjoint_iff]
    by_contra h
    have hdvd := Subgroup.card_dvd_of_le (show W ⊓ Q ≤ W from inf_le_left)
    rw [hw] at hdvd
    rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd _ hdvd with h1|h2
    · exact h (Subgroup.card_eq_one.mp h1)
    · have hk : W ≤ Q := inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h2,hw]))
      exact hne (Subgroup.eq_of_le_of_card_ge hk (by rw [hw,hq]))
  obtain ⟨m,A,hW,hQ⟩ := separating_extension W Q hc hw hd
  let U := resLat X k
  let V := resLat Y l
  let P := periodicRef ℤ_[p] (r.comp k) t ht m
  have px : Periods ℤ_[p] (r.comp k) t ht P := Periods.basic _
  have py : Periods ℤ_[p] (s.comp l) t ht P := he ▸ px
  have hU := periods_projective px U hx
  have hV := periods_projective py V hy
  obtain ⟨a,ha⟩ := compare_exists P A U hU
  obtain ⟨b,hb⟩ := compare_exists P A V hV
  apply stable_intersection U V hV ha hb _ _ hf
  · apply (comparison_detection k r t ht X Q hq hx ix nx hX px ha).2
    have h := projective_restrict_ext _ hU Q
    rw [tensor_res] at h
    exact (st_agree h (compare_restrict ha Q.subtype) (compare_section _ _ _ hQ)).trans (st_zero _)
  · apply (comparison_detection l s t ht Y W hw hy iy ny hY py hb).1
    have h := projective_restrict_ext _ hV W
    rw [tensor_res] at h
    exact st_inverse (compare_restrict hb W.subtype) h hW

omit [Fintype G] in
theorem absent_factor (U V : Lat ℤ_[p] G) (h : latProj U ∨ latProj V)
    {f : V.V →ₗ[ℤ_[p]] U.V} (hf : intertwines V U f) :
    ∃ (m : ℕ) (i : V.ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] G] (Fin m → MonoidAlgebra ℤ_[p] G))
      (j : (Fin m → MonoidAlgebra ℤ_[p] G) →ₗ[MonoidAlgebra ℤ_[p] G] U.ρ.asModule),
      ∀ x, j (i x) = groupMap hf x := by
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] (MonoidAlgebra ℤ_[p] G) U.ρ.asModule
  apply finite_factor
  apply through_factors
  rcases h with h|h
  · exact ⟨U,f,LinearMap.id,h,hf,fun _ _ => rfl,fun _ => rfl⟩
  · exact ⟨V,LinearMap.id,f,h,fun _ _ => rfl,hf,fun _ => rfl⟩

end PrimeOrder
