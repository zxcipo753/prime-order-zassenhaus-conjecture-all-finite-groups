module
public import PrimeOrder.StableRing

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {R G H T : Type} [CommRing R] [Group G] [Group H] [CommGroup T] [Fintype T]
    {X : Lat R G} {f g : Module.End R X.V} {n : ℕ}

abbrev StEnd (X : Lat R G) := stableRing (MonoidAlgebra R G) X.ρ.asModule

def st {f : Module.End R X.V} (h : intertwines X X f) : StEnd X :=
  stableClass (groupMap h)

theorem st_agree {P A : Loop R G n} [Fintype G] (hp : allProj (tensorExt X P))
    (a : compareAt P A X f) (b : compareAt P A X g) :
    st (compare_eqv a) = st (compare_eqv b) :=
  stable_eq.mpr (through_factors (eqv_sub (compare_eqv a) (compare_eqv b)) (compare_unique hp a b))

theorem eqv_one (X : Lat R G) : intertwines X X 1 := fun _ _ => rfl

theorem eqv_mul (a : intertwines X X f) (b : intertwines X X g) :
    intertwines X X (f*g) := eqv_comp a b

theorem eqv_pow (a : intertwines X X f) (n : ℕ) : intertwines X X (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact eqv_one X
  | succ n ih => rw [pow_succ]; exact eqv_mul ih a

theorem eqv_res (a : intertwines X X f) (k : H →* G) :
    intertwines (resLat X k) (resLat X k) f := fun g => a (k g)

theorem st_mul (a : intertwines X X f) (b : intertwines X X g) :
    st (eqv_mul a b) = st a * st b := map_mul (Ideal.Quotient.mk _) (groupMap a) (groupMap b)

theorem st_one (X : Lat R G) : st (eqv_one X) = 1 :=
  map_one (Ideal.Quotient.mk (projectiveIdeal (MonoidAlgebra R G) X.ρ.asModule))

theorem st_sub (a : intertwines X X f) (b : intertwines X X g) :
    st (eqv_sub a b) = st a - st b := map_sub (Ideal.Quotient.mk _) (groupMap a) (groupMap b)

theorem st_pow (a : intertwines X X f) (n : ℕ) : st (eqv_pow a n) = st a ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact st_one X
  | succ n ih => simp only [pow_succ]; exact (st_mul (eqv_pow a n) a).trans (by rw [ih])

theorem st_zero (X : Lat R G) : st (show intertwines X X 0 from fun _ _ => by simp) = 0 :=
  map_zero (Ideal.Quotient.mk (projectiveIdeal (MonoidAlgebra R G) X.ρ.asModule))

theorem st_unit (h : intertwines X X f) (hu : IsUnit f) : IsUnit (st h) := by
  have hh : IsUnit (groupMap h) := (Module.End.isUnit_iff _).mpr ((Module.End.isUnit_iff f).mp hu)
  exact hh.map (Ideal.Quotient.mk _)

variable {p : ℕ} [Fact p.Prime] [Fintype G]

theorem st_finite (X : Lat ℤ_[p] G) : Finite (StEnd X) := by
  have : Module.Free ℤ_[p] X.ρ.asModule := Module.Free.of_equiv X.ρ.asModuleEquiv.symm
  exact finite_stable_ring (p := p) (G := G) (V := X.ρ.asModule)

theorem detect_stable_unit (X : Lat ℤ_[p] G) (hind : indecomposable X.ρ)
    (Q : Subgroup G) (hq : Nat.card Q = p) (hn : ¬latProj (resLat X Q.subtype))
    {a : Module.End ℤ_[p] X.V} (ha : intertwines X X a)
    (hu : IsUnit (st (eqv_res ha Q.subtype))) : IsUnit a := by
  have cyc := isCyclic_of_prime_card hq
  let _ : CommGroup Q := IsCyclic.commGroup
  let V := resLat X Q.subtype
  have hF : Module.Free ℤ_[p] V.ρ.asModule := Module.Free.of_equiv V.ρ.asModuleEquiv.symm
  let f := groupMap (eqv_res ha Q.subtype)
  let S := MonoidAlgebra ℤ_[p] Q
  let π := Ideal.Quotient.mk (projectiveIdeal S V.ρ.asModule)
  obtain ⟨u,he⟩ := hu
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (I := projectiveIdeal S V.ρ.asModule)
    (↑u⁻¹ : StEnd V)
  have h : π 1 = π (b*f) := by
    change ↑u = π f at he
    rw [map_one,map_mul,← he,show π b = ↑u⁻¹ from hb,Units.inv_mul]
  obtain ⟨i,hi⟩ := stable_eq.mp h
  let ρ : Representation ℤ_[p] G V.ρ.asModule := X.ρ
  have hc : Fintype.card Q = p := by rw [← Nat.card_eq_fintype_card,hq]
  obtain ⟨w,hw,_⟩ := detect_automorphism (V := V.ρ.asModule) (U := Q) ρ hind hc hn f b
    (fun g => LinearMap.ext (ha g)) i
    (Finsupp.linearCombination S (_root_.id : V.ρ.asModule → V.ρ.asModule)) hi
  exact (Module.End.isUnit_iff _).mpr
    ((Module.End.isUnit_iff _).mp (show IsUnit (f.restrictScalars ℤ_[p]) from ⟨w,hw⟩))

theorem st_inverse {X : Lat ℤ_[p] G} {P A : Loop ℤ_[p] G n}
    {a : Module.End ℤ_[p] X.V} (h : compareAt P A X a)
    (hp : allProj (tensorExt X P)) (ht : allProj A) :
    IsUnit (st (compare_eqv h)) := by
  have := st_finite X
  obtain ⟨b,hb,_,he⟩ := compare_inverse hp (projective_tensor_ext X ht) h
  have hh : st (eqv_one X) = st (eqv_mul (compare_eqv h) hb) :=
    stable_eq.mpr (through_factors (eqv_sub (eqv_one X) (eqv_mul (compare_eqv h) hb)) he)
  rw [st_one,st_mul (compare_eqv h) hb] at hh
  exact IsUnit.of_mul_eq_one _ hh.symm

inductive Periods (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) :
    {n : ℕ} → Loop R G n → Prop where
  | basic (m : ℕ) : Periods R r t ht (periodicRef R r t ht m)
  | join {m n : ℕ} {P : Loop R G m} {D : Loop R G n} :
    Periods R r t ht P → Periods R r t ht D → Periods R r t ht (splice P D)

theorem periods_projective {r : G →* T} {t : T} {ht : ∀ x, x ∈ Subgroup.zpowers t}
    {P : Loop ℤ_[p] G n} (h : Periods ℤ_[p] r t ht P) (X : Lat ℤ_[p] G)
    (hx : latProj (resLat X r.ker.subtype)) : allProj (tensorExt X P) := by
  induction h with
  | basic m => exact periodic_projective r t ht X hx m
  | join _ _ a b => rw [tensor_splice]; exact projective_splice b a

theorem compare_complement {r : G →* T} {t : T} {ht : ∀ x, x ∈ Subgroup.zpowers t}
    {P A : Loop ℤ_[p] G n} (h : Periods ℤ_[p] r t ht P) (X : Lat ℤ_[p] G)
    (hx : latProj (resLat X r.ker.subtype)) {a : Module.End ℤ_[p] X.V}
    (ha : compareAt P A X a) (m : ℕ) (hm : 0 < m) :
    ∃ (l : ℕ) (D B : Loop ℤ_[p] G l) (b : Module.End ℤ_[p] X.V),
      Periods ℤ_[p] r t ht D ∧ ∃ hb : compareAt D B X b,
      ∀ (K : Type) [Group K] [Fintype K] (k : K →* G),
        allProj (tensorExt (resLat X k) (resExt k D)) →
        st (eqv_res (compare_eqv hb) k) =
          1 - st (eqv_res (compare_eqv ha) k)^m := by
  have aux (i : ℕ) : ∃ (l : ℕ) (D C : Loop ℤ_[p] G l), Periods ℤ_[p] r t ht D ∧
      compareAt D C X (a^(i+1)) := by
    induction i with
    | zero => rw [pow_one]; exact ⟨_,P,A,h,ha⟩
    | succ i ih =>
      obtain ⟨l,D,C,hd,hc⟩ := ih
      rw [pow_succ]
      exact ⟨_,_,_,Periods.join hd h,compare_splice ha hc⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨l,D,C,hd,hc⟩ := aux i
  obtain ⟨B,hb⟩ := compare_difference D C
  obtain ⟨u,v,hu,hv,he⟩ := hb D X (periods_projective hd X hx)
  refine ⟨l,D,B,u-v,hd,he,fun K _ _ k hD => ?_⟩
  have h1 := st_agree hD (compare_restrict hu k) (compare_identity _ _)
  have h2 := st_agree hD (compare_restrict hv k) (compare_restrict hc k)
  have hu' := eqv_res (compare_eqv hu) k
  have hv' := eqv_res (compare_eqv hv) k
  have h1' : st hu' = 1 := h1.trans (st_one _)
  have h2' : st hv' = st (eqv_res (compare_eqv ha) k)^(i+1) :=
    h2.trans (st_pow _ _)
  exact (st_sub hu' hv').trans (by rw [h1',h2'])

end PrimeOrder
