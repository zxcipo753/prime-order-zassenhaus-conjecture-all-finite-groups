module
public import PrimeOrder.PowerRoute

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {H K I T : Type} [Group H] [Group K] [CommGroup T] [Fintype T]
  [Fintype I] [LinearOrder I] [Fintype K] {m n p : ℕ} [Fact p.Prime]
  {r : K →* T} {t : T} {ht : ∀ x, x ∈ Subgroup.zpowers t}
  {P L : Loop ℤ_[p] K n} {X : Lat ℤ_[p] K} {a : Module.End ℤ_[p] X.V}
  (A : Translations H K I) (F : Frame (line ℤ_[p] K) (n+1))

theorem route_factor_long {j : ℕ}
    (h : route F.U F.D F.P 0 L F.i F.z) (hn : Even (n+1))
    (hp : Periods ℤ_[p] r t ht P) (ha : compareAt P L X a)
    (i : I) (k : K →* H) (he : ∀ g, A.perm (k g) i = i ∧ A.offset (k g) i = g)
    {B : Loop ℤ_[p] H (2*j+1+1+n)} (hb : readsRoutes A F B)
    (hl : 2*j+1+1+n+1 = gridSize I (n+1))
    {D : Loop ℤ_[p] K (2*j+1+1+n)} (hD : Periods ℤ_[p] r t ht D)
    (hx : latProj (resLat X r.ker.subtype)) :
    ∃ c : Module.End ℤ_[p] X.V, intertwines X X c ∧ compareAt D (resExt k B) X (c*a) := by
  let U := totalGrid A F
  have e₁ : 0+n+1 ≤ gridSize I (n+1) := by omega
  have e₂ : (n+1)+(2*j+1)+1 = gridSize I (n+1) := by omega
  let Y := cycleLat U (n+1)
  let u := (cycleSpace U (n+1)).subtype
  obtain ⟨C,hC,ec⟩ := cut_interval U (n := n) (l := 0) e₁
    (grid_base_cycles A F) (Y := Y) (j := u) (by rw [zero_add];exact cycle_inclusion U _)
  obtain ⟨E,hE,_⟩ := cut_interval U (n := 2*j+1) (l := n+1) e₂.le
    (cycle_inclusion U (n+1)) (Y := line ℤ_[p] H) (j := scalarLine (gridTop I F))
    (by rw [e₂];exact grid_top_cycles A F hn)
  have hw := hb H (MonoidHom.id H) (splice E C) (by
    have hc := route_splice hC (by rw [zero_add];exact hE : route _ _ _ _ E _ _)
    exact hc)
  have rid {l : ℕ} {W Z : Lat ℤ_[p] H} (S : Extension l W Z) : resExt (MonoidHom.id H) S = S := by
    induction l generalizing W with
    | zero => rfl
    | succ l ih => simp only [resExt,ih];rfl
  rw [rid] at hw
  have hmap := links_res k hw
  rw [res_splice] at hmap
  have fr := corner_first A F h hn i k he
  have route_end {V : Lat ℤ_[p] K} {l : ℕ} {W Z : Lat ℤ_[p] K}
      {S : Extension l W Z} {d : Module.End ℤ_[p] V.V} {P' : ℕ → V.V → Prop}
      {f : W.V →ₗ[ℤ_[p]] V.V} {g : Z.V →ₗ[ℤ_[p]] V.V}
      {q : ℕ} (hr : route V d P' q S f g) : ∀ z, P' (q+l+1) (g z) ∧ d (g z) = 0 := by
    induction l generalizing q W with
    | zero =>
      obtain ⟨b,_,h₁,h₂,h₃⟩ := hr
      intro z
      rw [← h₃]
      exact ⟨h₁ _,by rw [h₂,ses_zero,map_zero]⟩
    | succ l ih =>
      obtain ⟨_,_,ht'⟩ := hr
      rw [show q+(l+1)+1=q+1+l+1 by omega]
      exact ih ht'
  let v := scalarLine (R := ℤ_[p]) (corner F {i})
  have hv (x) : v x ∈ cycleSpace U (n+1) := by
    have ht' := route_end (V := resLat (totalLat A F) k) fr x
    rw [zero_add] at ht'
    exact ht'
  let f := v.codRestrict _ hv
  have link := ec K k _ _ L LinearMap.id f fr
  have proj := periodic_projective r t ht X hx j
  obtain ⟨c,hc,hca⟩ := comparison_prefix ha proj link
  rw [period_unique (Periods.join (.basic j) hp) hD] at hca
  exact ⟨c,hc,compare_change hca hmap⟩

theorem route_factor (h : route F.U F.D F.P 0 L F.i F.z) (hn : Even (n+1))
    (hp : Periods ℤ_[p] r t ht P) (ha : compareAt P L X a)
    (i : I) (k : K →* H) (he : ∀ g, A.perm (k g) i = i ∧ A.offset (k g) i = g)
    {B : Loop ℤ_[p] H m} (hb : readsRoutes A F B) (hl : m+1 = gridSize I (n+1))
    {D : Loop ℤ_[p] K m} (hD : Periods ℤ_[p] r t ht D)
    (hx : latProj (resLat X r.ker.subtype)) :
    ∃ c : Module.End ℤ_[p] X.V, intertwines X X c ∧ compareAt D (resExt k B) X (c*a) := by
  have inst : Nonempty I := ⟨i⟩
  unfold gridSize at hl
  by_cases hc : Fintype.card I = 1
  · rw [hc,one_mul] at hl
    have eq := Nat.succ.inj hl
    subst m
    have h' := corner_first A F h hn i k he
    have ee : ({i} : Finset I) = univ := Finset.eq_of_subset_of_card_le
      (subset_univ _) (by simp [hc])
    rw [ee,corner_full] at h'
    have u := compare_change ha (hb K k L h')
    rw [period_unique hD hp]
    exact ⟨1,eqv_one X,by rw [one_mul];exact u⟩
  · have hpos := Fintype.card_pos (α := I)
    obtain ⟨v,hv⟩ : ∃ v, Fintype.card I = v+2 := ⟨Fintype.card I-2,by omega⟩
    rw [hv,Nat.succ_mul] at hl
    have e : Even ((v+1)*(n+1)) := hn.mul_left _
    obtain ⟨d,hd⟩ := e
    have pos : 0 < (v+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have eq : m = 2*j+1+1+n := by omega
    subst m
    apply route_factor_long A F h hn hp ha i k he hb _ hD hx
    exact hl.trans (by rw [gridSize,hv];ring)

end PrimeOrder
