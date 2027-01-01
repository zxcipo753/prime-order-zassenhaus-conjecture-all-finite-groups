module
public import PrimeOrder.InducedAction

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R C I : Type} [CommRing R] [Fintype C] [Fintype I] {d : C → ℕ}
    {D S : Module.End R (C → R)} {a : C → R}

def evalPower (I : Type) [Fintype I] (r : (C → R) →ₗ[R] R) : ((I → C) → R) →ₗ[R] R :=
  ∑ t, (∏ i, r (Pi.basisFun R C (t i))) • LinearMap.proj t

theorem eval_pure (r : (C → R) →ₗ[R] R) (v : I → C → R) :
    evalPower I r (pureCoeffs v) = ∏ i, r (v i) := by
  have h (i : I) : r (v i) = ∑ c, r (Pi.basisFun R C c) * v i c := by
    conv => lhs; rw [← (Pi.basisFun R C).sum_repr (v i)]
    simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [h]
  rw [Fintype.prod_sum,evalPower,LinearMap.sum_apply]
  exact sum_congr rfl fun t _ => by rw [prod_mul_distrib]; rfl

variable [LinearOrder I]

theorem box_degree (hD : changes d D 0 1) {n : ℕ} {x : (I → C) → R}
    (hx : x ∈ layer R I d (n+1)) :
    totalBoundary I d D x ∈ layer R I d n := by
  unfold totalBoundary
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => slot_degree hD i hx rfl

theorem box_reduce (hD : changes d D 0 1) (hS : changes d S 1 0)
    (hsq : ∀ x, D (D x) = 0) (r : (C → R) →ₗ[R] R)
    (hom : ∀ v, D (S v) + S (D v) = v - r v • a) (c : C)
    {n : ℕ} {x : (I → C) → R} (hx : x ∈ layer R I d n)
    (hz : totalBoundary I d D x = 0) (s : Finset I) :
    ∃ y ∈ layer R I d (n+1), ∃ z : (I → C) → R, ∀ t : I → C,
      (x - totalBoundary I d D y) t =
        (∏ j ∈ s, a (t j)) * z (fun j => if j ∈ s then c else t j) := by
  let B := totalBoundary I d D
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,x,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,u,he⟩ := ih
    let z := x - B y
    have hzm : z ∈ layer R I d n := Submodule.sub_mem _ hx (box_degree hD hy)
    have hzz : B z = 0 := by
      unfold z B
      rw [map_sub,hz,total_square hD hsq,sub_zero]
    let k := slot d S i z
    have hk : k ∈ layer R I d (n+1) := slot_degree hS i hzm rfl
    refine ⟨y+k,Submodule.add_mem _ hy hk,fun t => r (fun b => u (update t i b)),fun t => ?_⟩
    rw [map_add,← sub_sub,Pi.sub_apply]
    have hw := slot_homotopy hD hS i z hzz t
    rw [hom,Pi.sub_apply,update_eq_self,Pi.smul_apply,smul_eq_mul] at hw
    change z t - B k t = _
    rw [hw,sub_sub_cancel,prod_insert hi]
    have eq : (fun b => z (update t i b)) = (∏ j ∈ s, a (t j)) •
        fun b => u (update (fun j => if j ∈ insert i s then c else t j) i b) := by
      funext b
      unfold z B
      rw [he,Pi.smul_apply,smul_eq_mul]
      congr 1
      · exact prod_congr rfl fun j hj => by rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      · congr 1
        funext j
        by_cases e : j = i <;> simp [e,hi]
    rw [eq,map_smul,smul_eq_mul,mul_comm _ (a (t i)),mul_assoc]

theorem box_cycles (hD : changes d D 0 1) (hS : changes d S 1 0)
    (hsq : ∀ x, D (D x) = 0) (r : (C → R) →ₗ[R] R)
    (hom : ∀ v, D (S v) + S (D v) = v - r v • a) (c : C)
    {n : ℕ} {x : (I → C) → R} (hx : x ∈ layer R I d n)
    (hz : totalBoundary I d D x = 0) :
    ∃ y ∈ layer R I d (n+1), ∃ b : R, x - totalBoundary I d D y =
      b • pureCoeffs (fun _ => a) := by
  obtain ⟨y,hy,u,he⟩ := box_reduce hD hS hsq r hom c hx hz univ
  refine ⟨y,hy,u (fun _ => c),?_⟩
  funext t
  rw [he,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp [pureCoeffs]

end PrimeOrder
