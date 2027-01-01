module
public import PrimeOrder.Factors

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {G H K I T : Type} [Group G] [Group H] [Group K] [CommGroup T] [Fintype T]
  [Fintype I] [LinearOrder I] {m n p : ℕ} [Fact p.Prime]
  {r : K →* T} {t : T} {ht : ∀ x, x ∈ Subgroup.zpowers t}
  {P L : Loop ℤ_[p] K n} {X : Lat ℤ_[p] K} {a : Module.End ℤ_[p] X.V}
  (A : Translations H K I) (F : Frame (line ℤ_[p] K) (n+1))

theorem power_route (h : route F.U F.D F.P 0 L F.i F.z) (hn : Even (n+1))
    (hp : Periods ℤ_[p] r t ht P) (ha : compareAt P L X a) (k : G →* K) (l : G →* H)
    (he : ∀ g, A.perm (l g) = Equiv.refl _ ∧ ∀ i, A.offset (l g) i = k g)
    (s : Finset I) (hs : s.Nonempty) :
    ∃ (d : ℕ) (D B : Loop ℤ_[p] G d), d+1 = s.card*(n+1) ∧
      Periods ℤ_[p] (r.comp k) t ht D ∧ compareAt D B (resLat X k) (a^s.card) ∧
      route (resLat (totalLat A F) l) (totalGrid A F).D
        (memberAt (U := totalLat A F) (totalGrid A F)) 0 B
        (scalarLine (gridBase I F)) (scalarLine (corner F s)) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have e := corner_route A F h hn s i hi k l (fun g => by rw [(he g).1];rfl)
      (fun g => (he g).2 i) (fun g j => by rw [(he g).1];rfl)
    have u := compare_restrict ha k
    have v := period_restrict k hp
    rw [Finset.card_insert_of_notMem hi]
    by_cases hx : s.Nonempty
    · obtain ⟨d,D,B,hd,hD,hB,hc⟩ := ih hx
      rw [← hd,← Nat.zero_add d] at e
      refine ⟨_,splice (resExt k P) D,splice (resExt k L) B,?_,.join v hD,?_,route_splice hc e⟩
      · rw [add_mul,one_mul,← hd];omega
      · rw [pow_succ']
        exact compare_splice hB u
    · have h0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hx
      subst s
      rw [card_empty,zero_mul,corner_empty] at e
      rw [card_empty,zero_add,one_mul,pow_one]
      exact ⟨_,_,_,rfl,v,u,e⟩

def readsRoutes (B : Loop ℤ_[p] H m) : Prop :=
  ∀ (G : Type) [Group G] (l : G →* H) (E : Loop ℤ_[p] G m),
    route (resLat (totalLat A F) l) (totalGrid A F).D
      (memberAt (U := totalLat A F) (totalGrid A F)) 0 E
      (scalarLine (gridBase I F)) (scalarLine (gridTop I F)) →
      links E (resExt l B) LinearMap.id LinearMap.id

omit [Fintype T] in
theorem route_target (hn : Even (n+1)) (hl : m+1 = gridSize I (n+1)) :
    ∃ B : Loop ℤ_[p] H m, readsRoutes A F B := by
  have e : 0+m+1 = gridSize I (n+1) := by omega
  obtain ⟨B,_,h⟩ := cut_interval (totalGrid A F) (n := m) (l := 0) e.le
    (grid_base_cycles A F) (Y := line ℤ_[p] H) (j := scalarLine (gridTop I F))
    (by rw [e];exact grid_top_cycles A F hn)
  exact ⟨B,fun G _ l E => h G l _ _ E LinearMap.id LinearMap.id⟩

theorem power_comparison [Nonempty I]
    (h : route F.U F.D F.P 0 L F.i F.z) (hn : Even (n+1))
    (hp : Periods ℤ_[p] r t ht P) (ha : compareAt P L X a) (k : G →* K) (l : G →* H)
    (he : ∀ g, A.perm (l g) = Equiv.refl _ ∧ ∀ i, A.offset (l g) i = k g)
    {B : Loop ℤ_[p] H m} (hb : readsRoutes A F B) (hl : m+1 = gridSize I (n+1))
    {D : Loop ℤ_[p] G m} (hD : Periods ℤ_[p] (r.comp k) t ht D) :
    compareAt D (resExt l B) (resLat X k) (a^Fintype.card I) := by
  obtain ⟨d,E,C,hd,pe,hc,hr⟩ := power_route A F h hn hp ha k l he univ univ_nonempty
  rw [card_univ] at hd hc
  rw [corner_full] at hr
  have eq : d = m := Nat.succ.inj (hd.trans hl.symm)
  subst d
  rw [period_unique pe hD] at hc
  exact compare_change hc (hb G l C hr)

end PrimeOrder
