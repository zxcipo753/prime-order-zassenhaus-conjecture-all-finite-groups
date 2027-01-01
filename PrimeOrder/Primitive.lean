module
public import PrimeOrder.Restrictions
public import PrimeOrder.Realization
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Finset
open scoped Classical
namespace PrimeOrder

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Fintype G]

theorem norm_divisible (X : Lat ℤ_[p] G) (hi : indecomposable X.ρ) (hn : ¬latProj X)
    (v : X.V) : ∃ w : X.V, X.ρ.norm v = (p : ℤ_[p]) • w := by
  let z := X.ρ.norm v
  have h (l : X.V →ₗ[ℤ_[p]] ℤ_[p]) : (p : ℤ_[p]) ∣ l z := by
    rw [← PadicInt.norm_lt_one_iff_dvd,← PadicInt.not_isUnit_iff]
    intro hu
    let D := l.smulRight v
    let F : Module.End ℤ_[p] X.V := ∑ g : G, (X.ρ g).comp (D.comp (X.ρ g⁻¹))
    have e (x) : F x = ∑ g : G, X.ρ g (D (X.ρ g⁻¹ x)) := by
      simp only [F,LinearMap.sum_apply,comp_apply]
    have hc (a : G) : Commute F (X.ρ a) := by
      apply LinearMap.ext
      intro x
      rw [Module.End.mul_apply,Module.End.mul_apply,e,e,map_sum]
      symm
      apply Fintype.sum_equiv (Equiv.mulLeft a)
      intro g
      simp only [Equiv.coe_mulLeft,mul_inv_rev,map_mul,Module.End.mul_apply,Representation.inv_self_apply]
    have hz : F z = l z • z := by
      rw [e]
      have hfix (g : G) : X.ρ g z = z := X.ρ.self_norm_apply _ _
      simp only [hfix,D,smulRight_apply,map_smul,← smul_sum]
      exact congrArg (l z • ·) (LinearMap.sum_apply _ _ _).symm
    rcases endomorphism_alternative X.ρ (no_idempotent X.ρ hi) F hc with h|⟨m,B,hB⟩
    · apply hn
      obtain ⟨u,hu'⟩ := h
      let I := (↑u⁻¹ : Module.End ℤ_[p] X.V)
      have hI (x) : F (I x) = x := by rw [← Module.End.mul_apply,← hu']; exact DFunLike.congr_fun u.val_inv x
      have comm (g x) : I (X.ρ g x) = X.ρ g (I x) := by
        apply ((Module.End.isUnit_iff F).mp (show IsUnit F from ⟨u,hu'⟩)).1
        rw [hI,← Module.End.mul_apply,(hc _).eq,Module.End.mul_apply,hI]
      apply (lat_norm X).mpr
      refine ⟨D.comp I,fun x => ?_⟩
      simp only [comp_apply,comm,← e,hI]
    · have pow (n : ℕ) : (F^n) z = (l z)^n • z := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,hz,smul_smul,pow_succ]
      have hd : (p : ℤ_[p]) ∣ (l z)^(m+1) * l z := by
        refine ⟨l (B z),?_⟩
        rw [← smul_eq_mul,← map_smul,← pow,hB,LinearMap.smul_apply,map_nsmul,nsmul_eq_mul]
      exact PadicInt.p_nonunit (isUnit_of_dvd_unit hd ((hu.pow _).mul hu))
  let b := Module.Free.chooseBasis ℤ_[p] X.V
  choose c hc using fun i => h (b.coord i)
  refine ⟨∑ i, c i • b i,?_⟩
  change z = _
  rw [smul_sum]
  exact (b.sum_repr z).symm.trans (sum_congr rfl fun i _ => by
    rw [smul_smul,← hc]; rfl)

def selectedComponents (N : Lat ℤ_[p] G) (Q : Subgroup G) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (X : I → Lat ℤ_[p] G) (i : ∀ j, (X j).V →ₗ[ℤ_[p]] N.V),
    (∀ j, intertwines (X j) N (i j)) ∧ (∀ j, indecomposable (X j).ρ) ∧
    (∀ j, ¬ latProj (resLat (X j) Q.subtype)) ∧
    ∃ r : ∀ j, N.V →ₗ[ℤ_[p]] (X j).V, (∀ j, intertwines N (X j) (r j)) ∧
      (∀ j v, r j (i j v) = v) ∧ ∀ v : N.V, ∑ j, i j (r j v) = v

theorem selected_norm (N : Lat ℤ_[p] G) (Q : Subgroup G) (h : selectedComponents N Q)
    (v : N.V) : ∃ w : N.V, N.ρ.norm v = (p : ℤ_[p]) • w := by
  obtain ⟨I,_,X,i,hi,hx,hn,r,_,_,hv⟩ := h
  let u := fun j => r j v
  have hu : ∑ j, i j (u j) = v := hv v
  choose w hw using fun j => norm_divisible (X j) (hx j) (fun e => hn j (lat_restrict _ e Q)) (u j)
  refine ⟨∑ j, i j (w j),?_⟩
  rw [← hu,map_sum,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [← map_smul,← hw]
  simp only [Representation.norm,LinearMap.sum_apply,map_sum,hi _ _ _]

variable {C T : Type} [Group C] [CommGroup T] [Fintype C] [Fintype T]

omit [Fintype C] [Fintype T] in
theorem invariants_free (N : Lat ℤ_[p] (C × T)) :
    Module.Free ℤ_[p] (fixedSpace (N.ρ.comp (MonoidHom.inl C T))) := by
  let : Module.IsTorsionFree ℤ_[p] N.V := Module.Free.instIsTorsionFree ℤ_[p] N.V
  exact inferInstance

omit [Fintype C] [Fintype T] in
theorem invariants_finite (N : Lat ℤ_[p] (C × T)) :
    Module.Finite ℤ_[p] (fixedSpace (N.ρ.comp (MonoidHom.inl C T))) := inferInstance

abbrev invariants (N : Lat ℤ_[p] (C × T)) : Lat ℤ_[p] T :=
  { V := _, free := invariants_free N, fin := invariants_finite N, ρ := fixedRep N.ρ }

theorem selected_fixed_norm (N : Lat ℤ_[p] (C × T)) (Q : Subgroup (C × T))
    (h : selectedComponents N Q) (hc : latProj (resLat N (MonoidHom.inl C T)))
    (v : (invariants N).V) :
    ∃ w : (invariants N).V, (invariants N).ρ.norm v = (p : ℤ_[p]) • w := by
  obtain ⟨D,hD⟩ := (lat_norm _).mp hc
  have hv : ∑ c : C, N.ρ (c,1) (D v.val) = v.val := by
    have e (c : C) : (resLat N (MonoidHom.inl C T)).ρ c v.val = v.val := v.property c
    have hh := hD v.val
    simp only [e] at hh
    exact hh
  obtain ⟨w,hw⟩ := selected_norm N Q h (D v.val)
  have he : ((invariants N).ρ.norm v).val = N.ρ.norm (D v.val) := by
    rw [Representation.norm,LinearMap.sum_apply,Submodule.coe_sum,Representation.norm,
      LinearMap.sum_apply,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro t _
    change N.ρ (1,t) v.val = ∑ c : C, N.ρ (c,t) (D v.val)
    calc
      _ = N.ρ (1,t) (∑ c : C, N.ρ (c,1) (D v.val)) := by rw [hv]
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro c _
        rw [← Module.End.mul_apply,← map_mul]; simp
  have hf (c : C) : N.ρ (c,1) w = w := by
    apply smul_right_injective N.V (Nat.cast_ne_zero (R := ℤ_[p]).mpr hp.out.ne_zero)
    dsimp only
    rw [← map_smul,← hw,Representation.self_norm_apply]
  exact ⟨⟨w,hf⟩,Subtype.ext (he.trans hw)⟩

theorem no_free_summand (N : Lat ℤ_[p] (C × T)) (Q : Subgroup (C × T))
    (h : selectedComponents N Q) (hc : latProj (resLat N (MonoidHom.inl C T)))
    (i : MonoidAlgebra ℤ_[p] T →ₗ[MonoidAlgebra ℤ_[p] T] (invariants N).ρ.asModule)
    (j : (invariants N).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] T] MonoidAlgebra ℤ_[p] T) :
    j.comp i ≠ LinearMap.id := by
  intro e
  let L := (invariants N).ρ
  let y := i 1
  obtain ⟨w,hw⟩ := selected_fixed_norm N Q h hc (L.asModuleEquiv y)
  have he := congrArg (fun v => j (L.asModuleEquiv.symm v)) hw
  have hy : j y = 1 := DFunLike.congr_fun e 1
  change j (L.asModuleEquiv.symm (L.norm (L.asModuleEquiv y))) =
    j (L.asModuleEquiv.symm ((p : ℤ_[p]) • w)) at he
  simp only [Representation.norm,LinearMap.sum_apply,map_sum,Representation.asModuleEquiv_symm_map_rho,
    LinearEquiv.symm_apply_apply,map_smul,hy,smul_eq_mul,mul_one] at he
  have hh : normLine ℤ_[p] T 1 = (p : ℤ_[p]) • j (L.asModuleEquiv.symm w) := by
    rw [← j.map_smul_of_tower]
    simpa only [normLine,toSpanSingleton_apply,one_smul,of_apply] using he
  have hd : (p : ℤ_[p]) ∣ 1 := by
    refine ⟨(j (L.asModuleEquiv.symm w)).coeff 1,?_⟩
    simpa only [normLine_coeff,coeff_smul,Finsupp.smul_apply,smul_eq_mul] using congrArg (fun z => z.coeff 1) hh
  exact PadicInt.p_nonunit (isUnit_of_dvd_unit hd isUnit_one)

omit [Fintype C] [Fintype T] in
theorem free_embedding {S M : Type} [Ring S] [AddCommGroup M] [Module S M]
    [Module.Free S M] [Nontrivial M] :
    ∃ (i : S →ₗ[S] M) (j : M →ₗ[S] S), j.comp i = LinearMap.id := by
  let b := Module.Free.chooseBasis S M
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  have : Nonempty (Module.Free.ChooseBasisIndex S M) := by
    by_contra! he
    apply hx
    apply b.repr.injective
    ext i
    exact isEmptyElim i
  let a := Classical.choice this
  let i : S →ₗ[S] M := (LinearMap.id : S →ₗ[S] S).smulRight (b a)
  refine ⟨i,b.coord a,LinearMap.ext fun t => ?_⟩
  change b.coord a (t • b a) = t
  simp [Module.Basis.coord_apply]

theorem rank_of_factors {R S L : Type} [CommRing R] [Ring S] [Algebra R S] [IsLocalRing R]
    [Module S R] [IsScalarTower R S R] [AddCommGroup L] [Module S L] [Module R L]
    [IsScalarTower R S L] (A : L →ₗ[S] R) (B : R →ₗ[S] L)
    (h : factors (LinearMap.id - B.comp A)) :
    Module.Projective S L ∨ (Module.Projective S A.ker ∧ Nonempty (L ≃ₗ[S] R × A.ker)) := by
  obtain ⟨i,hi⟩ := h
  exact rank_one_split A B i (Finsupp.linearCombination S (_root_.id : L → L)) hi

set_option maxHeartbeats 600000 in
theorem fixed_rank_one (N : Lat ℤ_[p] (C × T)) (Q : Subgroup (C × T))
    (h : selectedComponents N Q) (hc : latProj (resLat N (MonoidHom.inl C T)))
    {d : ℕ} (hT : Fintype.card T = p^d)
    (A : (invariants N).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule)
    (B : (line ℤ_[p] T).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] T] (invariants N).ρ.asModule)
    (hr : factors (LinearMap.id - B.comp A)) :
    Subsingleton (invariants N).ρ.asModule ∨ Nonempty
      ((invariants N).ρ.asModule ≃ₗ[MonoidAlgebra ℤ_[p] T] (line ℤ_[p] T).ρ.asModule) := by
  let S := MonoidAlgebra ℤ_[p] T
  let X := (invariants N).ρ.asModule
  let _ : Module S ℤ_[p] := inferInstanceAs (Module S (line ℤ_[p] T).ρ.asModule)
  have : IsScalarTower ℤ_[p] S ℤ_[p] :=
    inferInstanceAs (IsScalarTower ℤ_[p] S (line ℤ_[p] T).ρ.asModule)
  have small {M : Type} [AddCommGroup M] [Module S M] [Module ℤ_[p] M]
      [IsScalarTower ℤ_[p] S M] [Module.Finite ℤ_[p] M]
      (u : M →ₗ[S] X) (v : X →ₗ[S] M) (e : v.comp u = LinearMap.id)
      (hm : Module.Projective S M) : Subsingleton M := by
    rcases subsingleton_or_nontrivial M with hM|hM
    · exact hM
    have := projective_free (W := M) hT hm
    obtain ⟨i,j,hj⟩ := free_embedding (S := S) (M := M)
    exfalso
    apply no_free_summand N Q h hc (u.comp i) (j.comp v)
    apply LinearMap.ext
    intro z
    change j ((v.comp u) (i z)) = z
    rw [e,id_apply]
    exact DFunLike.congr_fun hj z
  rcases rank_of_factors (R := ℤ_[p]) (S := S) (L := X) A B hr with hX|⟨hk,⟨e⟩⟩
  · exact Or.inl (small LinearMap.id LinearMap.id rfl hX)
  · let u := e.symm.toLinearMap.comp (inr S ℤ_[p] A.ker)
    let v := (snd S ℤ_[p] A.ker).comp e.toLinearMap
    have hsplit : v.comp u = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change (e (e.symm (0,x))).2 = x
      rw [e.apply_symm_apply]
    have : Module.Finite ℤ_[p] A.ker := Module.Finite.of_surjective (v.restrictScalars ℤ_[p])
      (fun x => ⟨u x,DFunLike.congr_fun hsplit x⟩)
    have hs := small u v hsplit hk
    let _ : Unique A.ker := uniqueOfSubsingleton 0
    exact Or.inr ⟨e.trans (LinearEquiv.prodUnique (R := MonoidAlgebra ℤ_[p] T) (M := (line ℤ_[p] T).ρ.asModule) (M₂ := A.ker))⟩

end PrimeOrder
