module
public import PrimeOrder.Face
public import PrimeOrder.Common

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R T G H : Type} [CommRing R] [Group G] [Group H] [CommGroup T]
  {m n : ℕ}

theorem res_splice (k : H →* G) {X Y Z : Lat R G} (B : Extension m Y Z)
    (A : Extension n X Y) :
    resExt k (splice B A) = splice (resExt k B) (resExt k A) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [resExt,splice,ih]

theorem splice_assoc (A : Loop R G n) (B : Loop R G m) {l : ℕ} (C : Loop R G l) :
    HEq (splice C (splice B A)) (splice (splice C B) A) := by
  have aux {n : ℕ} {X Y Z W : Lat R G} (D : Extension n X Y) (E : Extension m Y Z)
      (F : Extension l Z W) :
      HEq (splice F (splice E D)) (splice (splice F E) D) := by
    induction n generalizing X with
    | zero => rfl
    | succ n ih =>
      have hh {i j : ℕ} (he : i = j) {U : Lat R G} (f : SES X U)
          {a : Extension i U W} {b : Extension j U W} (e : HEq a b) :
          HEq (show Extension (i+1) X W from ⟨U,f,a⟩)
            (show Extension (j+1) X W from ⟨U,f,b⟩) := by
        subst j
        rw [eq_of_heq e]
      exact hh (i := l+1+(m+1+n)) (j := l+1+m+1+n) (by omega) D.2.1 (ih D.2.2)
  exact aux A B C

variable [Fintype T] [IsDomain R] [IsPrincipalIdealRing R]
  {r : G →* T} {t : T} {ht : ∀ x, x ∈ Subgroup.zpowers t}

theorem period_join (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) (m n : ℕ) :
    HEq (splice (periodicRef R r t ht m) (periodicRef R r t ht n))
      (periodicRef R r t ht (m+n+1)) := by
  induction n with
  | zero =>
    exact HEq.rfl
  | succ n ih =>
    have hh {i j : ℕ} (e : i = j) {a : Loop R G i} {b : Loop R G j} (he : HEq a b) :
        HEq (splice a (cyclePeriod R r t ht)) (splice b (cyclePeriod R r t ht)) := by
      subst j
      rw [eq_of_heq he]
    exact (splice_assoc (cyclePeriod R r t ht) (periodicRef R r t ht n) (periodicRef R r t ht m)).trans (hh (by omega) ih)

theorem periods_normal {P : Loop R G n} (h : Periods R r t ht P) :
    ∃ m : ℕ, n = 2*m+1 ∧ HEq P (periodicRef R r t ht m) := by
  induction h with
  | basic m => exact ⟨m,rfl,HEq.rfl⟩
  | @join i j D B _ _ hd hb =>
    obtain ⟨u,e,f⟩ := hd
    obtain ⟨v,g,h⟩ := hb
    subst i j
    rw [eq_of_heq f,eq_of_heq h]
    exact ⟨u+v+1,by omega,period_join r t ht u v⟩

theorem period_unique {P A : Loop R G n} (hp : Periods R r t ht P)
    (ha : Periods R r t ht A) : P = A := by
  obtain ⟨m,e,f⟩ := periods_normal hp
  obtain ⟨l,g,h⟩ := periods_normal ha
  have : m = l := by omega
  subst l
  exact eq_of_heq (f.trans h.symm)

theorem period_restrict (k : H →* G) {P : Loop R G n} (hp : Periods R r t ht P) :
    Periods R (r.comp k) t ht (resExt k P) := by
  obtain ⟨m,rfl,h⟩ := periods_normal hp
  rw [eq_of_heq h,periodic_res]
  exact .basic _

end PrimeOrder
