module
public import PrimeOrder.Leading

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {H K T : Type} [Group H] [Group K] [CommGroup T] [Fintype T]
  [Fintype K] [Fintype H] {n p : ℕ} [Fact p.Prime]

theorem tensor_induction (k : K →* H) (hk : Function.Injective k)
    (r : H →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] H) (hx : latProj (resLat X r.ker.subtype))
    (Q : Subgroup K) (hc : ∀ q ∈ Q, k q ∈ Subgroup.center H)
    (P L : Loop ℤ_[p] K n) (hp : Periods ℤ_[p] (r.comp k) t ht P)
    (a : Module.End ℤ_[p] X.V) (ha : compareAt P L (resLat X k) a) :
    ∃ (m : ℕ) (B : Loop ℤ_[p] H (2*m+1)) (b : Module.End ℤ_[p] X.V),
      (2*m+1)+1 = k.range.index * (n+1) ∧
      ∃ hb : compareAt (periodicRef ℤ_[p] r t ht m) B X b,
        (∃ c : StEnd (resLat X k),
          st (eqv_res (compare_eqv hb) k) = st (compare_eqv ha) * c ∧
          st (eqv_res (compare_eqv hb) k) = c * st (compare_eqv ha)) ∧
        st (eqv_res (eqv_res (compare_eqv hb) k) Q.subtype) =
          st (eqv_res (compare_eqv ha) Q.subtype) ^ k.range.index := by
  let I := H ⧸ k.range
  let _ := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have hi : Fintype.card I = k.range.index := (Nat.card_eq_fintype_card (α := I)).symm
  obtain ⟨A,i,he,hoff⟩ := induced_offsets k hk
  obtain ⟨F,hF⟩ := extension_frame L
  have hn : Even (n+1) := by
    obtain ⟨j,hj,_⟩ := periods_normal hp
    exact ⟨j+1,by omega⟩
  have e : ∃ m : ℕ, 2*m+1+1 = gridSize I (n+1) := by
    have pos : 0 < gridSize I (n+1) := Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)
    have even : Even (gridSize I (n+1)) := hn.mul_left _
    obtain ⟨j,hj⟩ := even
    exact ⟨j-1,by omega⟩
  obtain ⟨m,hm⟩ := e
  obtain ⟨B,hB⟩ := route_target A F hn hm
  let D := periodicRef ℤ_[p] r t ht m
  obtain ⟨b,hb⟩ := compare_exists D B X (periodic_projective r t ht X hx m)
  have hkb := compare_restrict hb k
  have hkx := embedding_kernel k hk r X hx
  have hd : Periods ℤ_[p] (r.comp k) t ht (resExt k D) := period_restrict k (.basic m)
  refine ⟨m,B,b,hm.trans (by rw [gridSize,hi]),hb,?_,?_⟩
  · obtain ⟨c,hc',hh⟩ := route_factor A F hF hn hp ha i k he hB hm hd hkx
    exact ⟨st hc',stable_product ha hkb (periods_projective hp _ hkx)
      (periods_projective hd _ hkx) hc' hh⟩
  · let l := k.comp Q.subtype
    have he' (q : Q) : A.perm (l q) = Equiv.refl _ ∧ ∀ i, A.offset (l q) i = Q.subtype q :=
      hoff q.val (hc q.val q.property)
    have hq : Periods ℤ_[p] ((r.comp k).comp Q.subtype) t ht (resExt l D) :=
      period_restrict l (Periods.basic m : Periods ℤ_[p] r t ht D)
    have u := power_comparison A F hF hn hp ha Q.subtype l he' hB hm hq
    have v := compare_restrict hb l
    have hz := periods_projective hq (resLat X l) (embedding_kernel l
      (hk.comp Q.subtype_injective) r X hx)
    rw [← hi]
    exact (st_agree hz v u).trans (st_pow (eqv_res (compare_eqv ha) Q.subtype) _)

theorem induction_proved (p : ℕ) [Fact p.Prime] : inductionLaw p := by
  intro K H T _ _ _ _ _ _ k hk r t ht X Q hc _ _ _ hx _ n P L hp a ha
  obtain ⟨m,B,b,_,hb,⟨c,hc',_⟩,eq⟩ := tensor_induction k hk r t ht X hx (Q.comap k)
    (fun _ he => hc he) P L hp a ha
  exact ⟨m,B,b,hb,⟨c,hc'⟩,eq⟩

end PrimeOrder
