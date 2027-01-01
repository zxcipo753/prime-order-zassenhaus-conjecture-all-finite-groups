module
public import PrimeOrder.Restrictions
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra
namespace PrimeOrder

variable {S M N : Type} [Ring S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N]

theorem finite_factor [Module.Finite S N] {f : M →ₗ[S] N} (h : factors f) :
    ∃ (n : ℕ) (i : M →ₗ[S] (Fin n → S)) (j : (Fin n → S) →ₗ[S] N),
      ∀ x, j (i x) = f x := by
  obtain ⟨n,P,⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv S N
  let j := e.toLinearMap.comp P.mkQ
  have hj : Function.Surjective j := e.surjective.comp P.mkQ_surjective
  obtain ⟨a,ha⟩ := h
  obtain ⟨l,hl⟩ := Module.projective_lifting_property j
    (Finsupp.linearCombination S (_root_.id : N → N)) hj
  exact ⟨n,l.comp a,j,fun x => (DFunLike.congr_fun hl (a x)).trans (ha x)⟩

def projectiveIdeal (S M : Type) [Ring S] [AddCommGroup M] [Module S M] :
    Ideal (Module.End S M) where
  carrier := {f | factors f}
  add_mem' := fun h k => factors_add h k
  zero_mem' := ⟨0,by simp⟩
  smul_mem' b _ h := factors_comp _ h b LinearMap.id

instance projectiveIdealTwoSided : (projectiveIdeal S M).IsTwoSided where
  mul_mem_of_left b h := factors_comp _ h LinearMap.id b

abbrev stableRing (S M : Type) [Ring S] [AddCommGroup M] [Module S M] :=
  (Module.End S M) ⧸ (projectiveIdeal S M)

abbrev stableClass (f : Module.End S M) : stableRing S M :=
  Ideal.Quotient.mk (projectiveIdeal S M) f

theorem stable_eq {f g : Module.End S M} : stableClass f = stableClass g ↔ factors (f-g) :=
  Ideal.Quotient.eq

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℤ_[p] V] [Module (MonoidAlgebra ℤ_[p] G) V]
    [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] G) V] [Module.Free ℤ_[p] V]

theorem stable_annihilator (f : Module.End (MonoidAlgebra ℤ_[p] G) V) :
    factors (Fintype.card G • f) := by
  let A := MonoidAlgebra ℤ_[p] G
  let F := Finsupp.linearCombination A (_root_.id : V → V)
  have hs : Function.Surjective (F.restrictScalars ℤ_[p]) :=
    Finsupp.linearCombination_surjective _ Function.surjective_id
  obtain ⟨s,hs'⟩ := Module.projective_lifting_property (F.restrictScalars ℤ_[p])
    (f.restrictScalars ℤ_[p]) hs
  let L : V →ₗ[A] (V →₀ A) :=
    { toFun x := ∑ g : G, of ℤ_[p] G g • s (of ℤ_[p] G g⁻¹ • x)
      map_add' x y := by simp only [smul_add,map_add,Finset.sum_add_distrib]
      map_smul' a x := by
        change (∑ g : G, of ℤ_[p] G g • s (of ℤ_[p] G g⁻¹ • a • x)) =
          a • ∑ g : G, of ℤ_[p] G g • s (of ℤ_[p] G g⁻¹ • x)
        induction a using MonoidAlgebra.induction_on with
        | of h =>
          rw [Finset.smul_sum]
          symm
          apply Fintype.sum_equiv (Equiv.mulLeft h)
          intro g
          change _ = of ℤ_[p] G (h*g) • s (of ℤ_[p] G (h*g)⁻¹ • of ℤ_[p] G h • x)
          rw [← mul_smul,← mul_smul,← map_mul,← map_mul,mul_inv_rev,inv_mul_cancel_right]
        | add a b ha hb => simp only [add_smul,smul_add,map_add,Finset.sum_add_distrib,ha,hb]
        | smul r a ha =>
          simp only [smul_assoc,smul_comm (of ℤ_[p] G _) r,map_smul,← Finset.smul_sum,ha] }
  have hF (x : V) : F (s x) = f x := DFunLike.congr_fun hs' x
  refine ⟨L,fun x => ?_⟩
  change F (∑ g : G, of ℤ_[p] G g • s (of ℤ_[p] G g⁻¹ • x)) = _
  simp only [map_sum,map_smul,hF,← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul,
    Finset.sum_const,Finset.card_univ,LinearMap.smul_apply]

theorem finite_stable_ring [Module.Finite ℤ_[p] V] :
    Finite (stableRing (MonoidAlgebra ℤ_[p] G) V) := by
  classical
  let A := MonoidAlgebra ℤ_[p] G
  let E := Module.End A V
  let B := stableRing A V
  let L : E →ₗ[ℤ_[p]] Module.End ℤ_[p] V := restrictScalarsₗ ℤ_[p] A V V ℤ_[p]
  have : Module.Finite ℤ_[p] E := Module.Finite.of_injective L (restrictScalars_injective ℤ_[p])
  obtain ⟨n,P,⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv ℤ_[p] E
  let F := e.toLinearMap.comp P.mkQ
  let π := Ideal.Quotient.mk (projectiveIdeal A V)
  have h : Function.Surjective (fun x => π (F x)) :=
    Ideal.Quotient.mk_surjective.comp (e.surjective.comp P.mkQ_surjective)
  choose s hs using h
  let c : ℤ_[p] := Fintype.card G
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let k := c.valuation
  let v := PadicInt.unitCoeff hc
  have ed : c ∣ (p : ℤ_[p]) ^ k := by
    refine ⟨↑v⁻¹,?_⟩
    have hh : c = ↑v * (p : ℤ_[p])^k := PadicInt.unitCoeff_spec hc
    conv => rhs; lhs; rw [hh]
    rw [mul_comm (↑v : ℤ_[p]),mul_assoc,Units.mul_inv,mul_one]
  let u : B → Fin n → ZMod (p^k) := fun b i => PadicInt.toZModPow k (s b i)
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  apply Finite.of_injective u
  intro a b hab
  have hd (i : Fin n) : c ∣ (s a - s b) i := by
    apply ed.trans
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      Pi.sub_apply,map_sub,sub_eq_zero]
    exact congrFun hab i
  choose z hz using hd
  have he : s a - s b = c • z := funext hz
  have he' : F (s a) - F (s b) = Fintype.card G • F z := by
    rw [← map_sub,he,map_smul,Nat.cast_smul_eq_nsmul]
  have eq : π (F (s a)) = π (F (s b)) := by
    apply Ideal.Quotient.eq.mpr
    rw [he']
    exact stable_annihilator (G := G) (p := p) _
  exact (hs a).symm.trans (eq.trans (hs b))

theorem stable_nilpotence [Module.Finite ℤ_[p] V]
    (f : Module.End (MonoidAlgebra ℤ_[p] G) V)
    (h : ∀ m : ℕ, 0 < m → IsUnit (stableClass (1-f^m))) :
    ∃ m : ℕ, factors (f^m) := by
  have := finite_stable_ring (p := p) (G := G) (V := V)
  obtain ⟨m,hm⟩ := finite_nilpotence (stableClass f) (fun m h' => by
    simpa only [stableClass,map_sub,map_one,map_pow] using h m h')
  refine ⟨m,(Ideal.Quotient.eq_zero_iff_mem (I := projectiveIdeal (MonoidAlgebra ℤ_[p] G) V) (a := f^m)).mp ?_⟩
  rw [map_pow]
  exact hm

end PrimeOrder
