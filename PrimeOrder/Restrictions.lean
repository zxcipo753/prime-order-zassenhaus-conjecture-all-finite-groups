module
public import PrimeOrder.FromExact
public import PrimeOrder.Comparison

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra
open scoped Classical
namespace PrimeOrder

variable {R G : Type} [CommRing R] [Group G]
    {X Y Z : Lat R G}

def groupMap {f : X.V →ₗ[R] Y.V} (h : intertwines X Y f) :
    X.ρ.asModule →ₗ[MonoidAlgebra R G] Y.ρ.asModule where
  toFun x := Y.ρ.asModuleEquiv.symm (f (X.ρ.asModuleEquiv x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by
    change Y.ρ.asModuleEquiv.symm (f (X.ρ.asModuleEquiv (a • x))) =
      a • Y.ρ.asModuleEquiv.symm (f (X.ρ.asModuleEquiv x))
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of,
        h,Representation.asModuleEquiv_symm_map_rho]
    | add a b ha hb => rw [add_smul,map_add,map_add,map_add,ha,hb,add_smul]
    | smul r a ha => rw [smul_assoc,map_smul,map_smul,map_smul,ha,smul_assoc]

theorem through_factors {f : X.V →ₗ[R] Y.V} (h : intertwines X Y f)
    (hf : through X Y f) : factors (groupMap h) := by
  obtain ⟨P,i,j,hp,hi,hj,he⟩ := hf
  have : Module.Projective (MonoidAlgebra R G) P.ρ.asModule := hp
  have eq : groupMap h = (groupMap hj).comp (groupMap hi) := by
    apply LinearMap.ext
    intro x
    exact congrArg Y.ρ.asModuleEquiv.symm (he (X.ρ.asModuleEquiv x)).symm
  rw [eq]
  exact factors_of_projective _ _

theorem through_unit {f : Module.End R X.V} (h : intertwines X X f)
    (hu : IsUnit f) (hf : through X X f) : latProj X := by
  have hbij := (Module.End.isUnit_iff f).mp hu
  have he : Function.Bijective (groupMap h) := hbij
  obtain ⟨u,eu⟩ := (Module.End.isUnit_iff (groupMap h)).mpr he
  exact projective_of_factor_unit u (eu.symm ▸ through_factors h hf)

variable {p : ℕ} [Fact p.Prime] [Fintype G]

theorem detect_on_subgroup (X : Lat ℤ_[p] G) (hind : indecomposable X.ρ)
    (Q : Subgroup G) (hq : Nat.card Q = p) (hn : ¬latProj (resLat X Q.subtype))
    (a : Module.End ℤ_[p] X.V) (ha : intertwines X X a)
    (b : Module.End ℤ_[p] X.V)
    (hb : intertwines (resLat X Q.subtype) (resLat X Q.subtype) b)
    (he : through (resLat X Q.subtype) (resLat X Q.subtype) (1-b*a)) :
    IsUnit a := by
  have cyc := isCyclic_of_prime_card hq
  let _ : CommGroup Q := IsCyclic.commGroup
  let V := resLat X Q.subtype
  obtain ⟨P,i,j,hp,hi,hj,he'⟩ := he
  have hP : Module.Projective (MonoidAlgebra ℤ_[p] Q) P.ρ.asModule := hp
  have hF : Module.Free ℤ_[p] V.ρ.asModule := Module.Free.of_equiv V.ρ.asModuleEquiv.symm
  have hV : intertwines V V a := fun g => ha g.val
  let ρ : Representation ℤ_[p] G V.ρ.asModule := X.ρ
  have hc : Fintype.card Q = p := by rw [← Nat.card_eq_fintype_card,hq]
  obtain ⟨u,hu,_⟩ := detect_automorphism (V := V.ρ.asModule) (U := Q) ρ hind hc hn
    (groupMap hV) (groupMap hb) (fun g => LinearMap.ext (ha g))
    (groupMap hi) (groupMap hj) (fun x => he' x)
  exact (Module.End.isUnit_iff _).mpr
    ((Module.End.isUnit_iff _).mp (show IsUnit ((groupMap hV).restrictScalars ℤ_[p]) from ⟨u,hu⟩))

variable {T : Type} [CommGroup T] [Fintype T]

theorem separating_comparison (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] G) (hX : latProj (resLat X r.ker.subtype))
    (hind : indecomposable X.ρ)
    (Q J : Subgroup G) (hc : Q ≤ Subgroup.center G) (hq : Nat.card Q = p)
    (hn : ¬latProj (resLat X Q.subtype)) (hd : Disjoint Q J) :
    ∃ a : Module.End ℤ_[p] X.V, intertwines X X a ∧ IsUnit a ∧
      through (resLat X J.subtype) (resLat X J.subtype) a := by
  obtain ⟨n,A,hA,hs⟩ := separating_extension Q J hc hq hd
  let P := periodicRef ℤ_[p] r t ht n
  have hp := periodic_projective r t ht X hX n
  obtain ⟨a,ha⟩ := compare_exists P A X hp
  have he := compare_eqv ha
  have hu : IsUnit a := by
    have hQ := projective_restrict_ext _ hp Q
    rw [tensor_res] at hQ
    obtain ⟨b,hb,hb',_⟩ := compare_inverse hQ
      (projective_tensor_ext (resLat X Q.subtype) hA) (compare_restrict ha Q.subtype)
    exact detect_on_subgroup X hind Q hq hn a he b hb hb'
  refine ⟨a,he,hu,?_⟩
  have hJ := projective_restrict_ext _ hp J
  rw [tensor_res] at hJ
  have h := compare_unique hJ (compare_restrict ha J.subtype) (compare_section _ _ _ hs)
  rwa [sub_zero] at h

theorem lemma8_restriction (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat ℤ_[p] G) (hX : latProj (resLat X r.ker.subtype))
    (hind : indecomposable X.ρ)
    (Q : Subgroup G) (hc : Q ≤ Subgroup.center G) (hq : Nat.card Q = p)
    (hn : ¬latProj (resLat X Q.subtype)) (J : Subgroup G) (hj : ¬ Q ≤ J) :
    Module.Projective (MonoidAlgebra ℤ_[p] J) (Representation.asModule (X.ρ.comp J.subtype)) := by
  have hd : Disjoint Q J := by
    rw [disjoint_iff]
    by_contra h
    have hdvd := Subgroup.card_dvd_of_le (show Q ⊓ J ≤ Q from inf_le_left)
    rw [hq] at hdvd
    rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd _ hdvd with h1|h2
    · exact h (Subgroup.card_eq_one.mp h1)
    · exact hj (inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h2,hq])))
  obtain ⟨a,ha,hu,hf⟩ := separating_comparison r t ht X hX hind Q J hc hq hn hd
  exact through_unit (X := resLat X J.subtype) (f := a) (fun g => ha g.val) hu hf

end PrimeOrder
