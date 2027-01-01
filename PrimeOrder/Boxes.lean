module
public import PrimeOrder.Slots
public import PrimeOrder.Rules

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {R I C : Type} [CommRing R] [Fintype I] [Fintype C] {d : C → ℕ}

def pureCoeffs (v : I → C → R) (t : I → C) : R := ∏ i, v i (t i)

def supported (d : C → ℕ) (n : ℕ) (x : C → R) : Prop :=
  ∀ i, x i ≠ 0 → d i = n

omit [Fintype I] [Fintype C] in
theorem pure_update [DecidableEq I] [Fintype I] (v : I → C → R) (t : I → C)
    (i : I) (c : C) : pureCoeffs v (update t i c) =
      v i c * ∏ j ∈ univ.erase i, v j (t j) := by
  rw [pureCoeffs,← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

omit [Fintype C] in
theorem pure_mem (v : I → C → R) (w : I → ℕ) (h : ∀ i, supported d (w i) (v i)) :
    pureCoeffs v ∈ layer R I d (∑ i, w i) := by
  intro t ne
  by_contra e
  apply ne
  apply sum_congr rfl
  exact fun i hi => h i _ (fun hz => e (prod_eq_zero hi hz))

theorem pure_basis (R : Type) [CommRing R] (t : I → C) :
    pureCoeffs (fun i => Pi.basisFun R C (t i)) = Pi.basisFun R (I → C) t := by
  funext s
  by_cases h : s = t
  · subst s
    simp [pureCoeffs,Pi.basisFun_apply]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [pureCoeffs,prod_eq_zero (mem_univ i) (by simp [Pi.basisFun_apply,hi])]
    simp [Pi.basisFun_apply,h]

theorem basis_supported (R : Type) [CommRing R] (d : C → ℕ) (c : C) :
    supported d (d c) (Pi.basisFun R C c) := by
  intro i hi
  by_cases h : i = c
  · rw [h]
  · simp [Pi.basisFun_apply,h] at hi

theorem pure_ext {F G : Module.End R ((I → C) → R)}
    (h : ∀ t : I → C, F (pureCoeffs (fun i => Pi.basisFun R C (t i))) =
      G (pureCoeffs (fun i => Pi.basisFun R C (t i)))) : F = G := by
  apply (Pi.basisFun R (I → C)).ext
  intro t
  simpa only [pure_basis] using h t

theorem supported_image {F : Module.End R (C → R)} {r s n m : ℕ} (hF : changes d F r s)
    {v : C → R} (hv : supported d n v) (e : n+r=m+s) :
    supported d m (F v) := by
  intro i hi
  rw [expand_entry] at hi
  by_contra ne
  apply hi
  apply sum_eq_zero
  intro j _
  by_cases a : entry F i j = 0
  · rw [a,zero_mul]
  by_cases b : v j = 0
  · rw [b,mul_zero]
  have := hF _ _ a
  have := hv j b
  omega

variable [LinearOrder I]

def reorder (σ : Equiv.Perm I) (f : I → Module.End R (C → R)) (v : I → C → R) :=
  fun i => f (σ.symm i) (v (σ.symm i))

def gradedPerm (d : C → ℕ) (σ : Equiv.Perm I) (f : I → Module.End R (C → R)) :
    Module.End R ((I → C) → R) :=
  (Pi.basisFun R (I → C)).constr R fun t =>
    paritySign R (crossing σ (bits d t)) •
      pureCoeffs (reorder σ f (fun i => Pi.basisFun R C (t i)))

theorem graded_pure (σ : Equiv.Perm I) (f : I → Module.End R (C → R))
    (v : I → C → R) (n : I → ℕ) (hv : ∀ i, supported d (n i) (v i)) :
    gradedPerm d σ f (pureCoeffs v) = paritySign R (crossing σ (fun i => n i)) •
      pureCoeffs (reorder σ f v) := by
  conv => lhs; rw [← (Pi.basisFun R (I → C)).sum_repr (pureCoeffs v)]
  funext t
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.basisFun_repr,gradedPerm,
    Module.Basis.constr_basis,Pi.smul_apply,smul_eq_mul]
  have hr (u : I → C → R) : pureCoeffs (reorder σ f u) t = ∏ i, f i (u i) (t (σ i)) := by
    unfold pureCoeffs
    rw [← Equiv.prod_comp σ]
    simp [reorder]
  rw [hr]
  simp_rw [expand_entry]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [hr,prod_mul_distrib]
  by_cases hz : pureCoeffs v u = 0
  · rw [hz,zero_mul,show ∏ i, v i (u i) = 0 from hz,mul_zero,mul_zero]
  have h : bits d u = fun i => (n i : ZMod 2) := by
    funext i
    exact congrArg Nat.cast (hv i _ (fun e => hz (prod_eq_zero (mem_univ i) e)))
  rw [h,mul_comm (pureCoeffs v u),mul_assoc]
  rfl

omit [Fintype C] in
theorem pure_slot (D : Module.End R (C → R)) (v : I → C → R) (n : I → ℕ)
    (hv : ∀ i, supported d (n i) (v i)) (i : I) :
    slot d D i (pureCoeffs v) = paritySign R (initialBits (fun j => n j) i) •
      pureCoeffs (update v i (D (v i))) := by
  funext t
  let b := ∏ j ∈ univ.erase i, v j (t j)
  have eq : (fun c => pureCoeffs v (update t i c)) = b • v i := by
    funext c
    rw [pure_update,Pi.smul_apply,smul_eq_mul,mul_comm]
  have e : pureCoeffs (update v i (D (v i))) t = b * D (v i) (t i) := by
    rw [pureCoeffs,← mul_prod_erase _ _ (mem_univ i),update_self,mul_comm]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [slot_apply,eq,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,e]
  by_cases h : b = 0
  · rw [h,zero_mul,mul_zero,mul_zero]
  congr 2
  apply sum_congr rfl
  intro j hj
  by_cases he : j = i
  · simp [he,prior]
  · have hn := hv j (t j) fun eq' => h (prod_eq_zero (mem_erase.mpr ⟨he,hj⟩) eq')
    rw [bits,hn]

theorem perm_preserves (σ : Equiv.Perm I) (f : I → Module.End R (C → R))
    (hf : ∀ i, changes d (f i) 0 0) (n : ℕ) {x : (I → C) → R}
    (hx : x ∈ layer R I d n) : gradedPerm d σ f x ∈ layer R I d n := by
  conv => arg 2; rw [← (Pi.basisFun R (I → C)).sum_repr x]
  rw [map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_smul,Pi.basisFun_repr]
  by_cases h : weight d t = n
  · rw [← pure_basis,graded_pure σ f _ (fun i => d (t i)) (fun i => basis_supported _ _ _)]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    have e : ∑ i, d (t (σ.symm i)) = n := (Equiv.sum_comp σ.symm (fun i => d (t i))).trans h
    rw [← e]
    exact pure_mem _ _ fun i => supported_image (hf _) (basis_supported _ _ _) rfl
  · rw [hx _ h,zero_smul]
    exact Submodule.zero_mem _

theorem perm_comp (σ τ : Equiv.Perm I) (f g : I → Module.End R (C → R))
    (hf : ∀ i, changes d (f i) 0 0) :
    gradedPerm d τ g * gradedPerm d σ f =
    gradedPerm d (σ.trans τ) (fun i => g (σ i) * f i) := by
  apply pure_ext
  intro t
  let v := fun i => Pi.basisFun R C (t i)
  let w := fun i => d (t (σ.symm i))
  have hv : ∀ i, supported d (d (t i)) (v i) := fun i => basis_supported _ _ _
  have hw : ∀ i, supported d (w i) (reorder σ f v i) :=
    fun i => supported_image (hf _) (hv _) rfl
  rw [Module.End.mul_apply,graded_pure _ _ _ _ hv,map_smul,graded_pure _ _ _ _ hw,
    graded_pure _ _ _ _ hv,smul_smul,← sign_add]
  have he : ∀ i, (w (σ i) : ZMod 2) = d (t i) := fun i => by simp [w]
  rw [crossing_compose σ τ _ (fun i => w i) he]
  congr 2
  funext j
  simp [reorder]

theorem perm_id (R : Type) [CommRing R] (I : Type) [LinearOrder I] [Fintype I] (d : C → ℕ) :
    gradedPerm d (Equiv.refl I) (fun _ => (1 : Module.End R (C → R))) = 1 := by
  apply pure_ext
  intro t
  rw [graded_pure _ _ _ (fun i => d (t i)) (fun i => basis_supported _ _ _),crossing_identity]
  rw [show paritySign R 0 = 1 from rfl,one_smul]; rfl

theorem perm_slot (σ : Equiv.Perm I) (f : I → Module.End R (C → R))
    (hf : ∀ i, changes d (f i) 0 0) {D : Module.End R (C → R)}
    (hD : changes d D 0 1) (he : ∀ i x, f i (D x) = D (f i x)) (i : I) :
    gradedPerm d σ f * slot d D i = slot d D (σ i) * gradedPerm d σ f := by
  apply pure_ext
  intro t
  let v := fun i => Pi.basisFun R C (t i)
  let n := fun i => d (t i)
  let w := fun i => n (σ.symm i)
  have hv : ∀ i, supported d (n i) (v i) := fun i => basis_supported _ _ _
  have hw : ∀ i, supported d (w i) (reorder σ f v i) :=
    fun i => supported_image (hf _) (hv _) rfl
  let v' := update v i (D (v i))
  let n' := update n i (n i - 1)
  have hv' : ∀ j, supported d (n' j) (v' j) := by
    intro j
    by_cases e : j = i
    · subst j
      unfold n' v'
      rw [update_self,update_self]
      intro c hc
      rw [expand_entry] at hc
      by_contra hn
      apply hc
      apply sum_eq_zero
      intro u _
      by_cases a : entry D c u = 0
      · rw [a,zero_mul]
      by_cases b : v i u = 0
      · rw [b,mul_zero]
      have := hD _ _ a
      have := hv i u b
      omega
    · unfold n' v'
      rw [update_of_ne e,update_of_ne e]
      exact hv j
  rw [Module.End.mul_apply,Module.End.mul_apply,pure_slot D v n hv,map_smul,
    graded_pure _ _ _ _ hv',graded_pure _ _ _ _ hv,map_smul,pure_slot D _ _ hw,
    smul_smul,smul_smul,← sign_add,← sign_add]
  have eq : reorder σ f v' = update (reorder σ f v) (σ i) (D (reorder σ f v (σ i))) := by
    funext j
    obtain ⟨j,rfl⟩ := σ.surjective j
    by_cases e : j = i <;> simp [e,v',reorder,he]
  rw [eq]
  by_cases hz : D (v i) = 0
  · have hu : pureCoeffs (update (reorder σ f v) (σ i) (D (reorder σ f v (σ i)))) = 0 := by
      funext t
      exact prod_eq_zero (mem_univ (σ i)) (by simp [reorder,← he,hz])
    rw [hu,smul_zero,smul_zero]
  have hn : n i ≠ 0 := by
    intro e
    apply hz
    funext c
    by_contra hh
    have := hv' i
    unfold v' n' at this
    rw [update_self,update_self] at this
    rw [expand_entry] at hh
    apply hh
    apply sum_eq_zero
    intro j _
    by_cases h : entry D c j = 0
    · rw [h,zero_mul]
    have := hD _ _ h
    exact mul_eq_zero_of_right _ (by by_contra he'; have := hv i j he'; omega)
  have eb : (n i : ZMod 2) + ↑(n i - 1) = 1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,← add_sub_assoc,bit_double]
    decide
  have hu : (fun j => (n' j : ZMod 2)) = update (fun j => (n j : ZMod 2)) i ↑(n i - 1) :=
    comp_update (fun k : ℕ => (k : ZMod 2)) n i (n i - 1)
  have ew : ∀ j, (w (σ j) : ZMod 2) = n j := fun j => by simp [w]
  rw [hu,crossing_change σ _ (fun j => w j) i ew _ eb,add_left_comm,← add_assoc (initialBits _ i) (initialBits _ i),
    bit_double,zero_add]

theorem perm_boundary (σ : Equiv.Perm I) (f : I → Module.End R (C → R))
    (hf : ∀ i, changes d (f i) 0 0) {D : Module.End R (C → R)}
    (hD : changes d D 0 1) (he : ∀ i x, f i (D x) = D (f i x)) (x : (I → C) → R) :
    gradedPerm d σ f (totalBoundary I d D x) = totalBoundary I d D (gradedPerm d σ f x) := by
  unfold totalBoundary
  rw [LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  exact Fintype.sum_equiv σ _ _ (fun i => DFunLike.congr_fun (perm_slot σ f hf hD he i) x)

end PrimeOrder
