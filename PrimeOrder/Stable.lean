module
public import PrimeOrder.Detection

@[expose] public section
noncomputable section

open LinearMap MonoidAlgebra
namespace PrimeOrder

variable {S W P F : Type*} [Ring S] [AddCommGroup W] [Module S W]
    [AddCommGroup P] [Module S P] [Module.Projective S P]
    [AddCommGroup F] [Module S F] [Module.Projective S F]

theorem retract_of_power_lift (f g : Module.End S W) (i : W →ₗ[S] P) (j : P →ₗ[S] W)
    (h : ∀ x, j (i x) = x - g (f x)) (φ : F →ₗ[S] W) (hφ : Function.Surjective φ)
    (n : ℕ) (L : W →ₗ[S] F) (hL : ∀ x, φ (L x) = (f^n) x) : Module.Projective S W := by
  obtain ⟨J,hJ⟩ := Module.projective_lifting_property φ j hφ
  obtain ⟨G,hG⟩ := Module.projective_lifting_property φ (g.comp φ) hφ
  have hj (x : P) : φ (J x) = j x := DFunLike.congr_fun hJ x
  have hg (x : F) : φ (G x) = g (φ x) := DFunLike.congr_fun hG x
  induction n generalizing L with
  | zero =>
    apply Module.Projective.of_split L φ
    rw [pow_zero] at hL
    exact LinearMap.ext hL
  | succ n ih =>
    apply ih ((J.comp i).comp (f^n) + G.comp L)
    intro x
    change φ (J (i ((f^n) x)) + G (L x)) = _
    rw [map_add,hj,hg,h,hL,pow_succ',Module.End.mul_apply,sub_add_cancel]

variable {p : ℕ} [hp : Fact p.Prime] {U : Type*} [CommGroup U] [Fintype U]
    {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module (MonoidAlgebra ℤ_[p] U) V]
    [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] U) V] [Module.Free ℤ_[p] V]

theorem divisible_lift (hc : Fintype.card U = p)
    (f : Module.End (MonoidAlgebra ℤ_[p] U) V) (B : Module.End ℤ_[p] V)
    (h : ∀ x, f x = p • B x) {Y : Type*} [AddCommGroup Y] [Module ℤ_[p] Y]
    [Module (MonoidAlgebra ℤ_[p] U) Y] [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] U) Y]
    (φ : Y →ₗ[MonoidAlgebra ℤ_[p] U] V) (hφ : Function.Surjective φ) :
    ∃ L : V →ₗ[MonoidAlgebra ℤ_[p] U] Y, ∀ x, φ (L x) = f x := by
  have he (r : MonoidAlgebra ℤ_[p] U) (x : V) : B (r • x) = r • B x := by
    apply smul_right_injective V (Nat.cast_ne_zero (R := ℤ_[p]).mpr hp.out.ne_zero)
    simp only [Nat.cast_smul_eq_nsmul, ← h, smul_comm p r, map_smul]
  obtain ⟨s,hs⟩ := Module.projective_lifting_property (φ.restrictScalars ℤ_[p]) B hφ
  have hφs (x : V) : φ (s x) = B x := DFunLike.congr_fun hs x
  refine ⟨averageLift s,fun x => ?_⟩
  change φ (∑ g : U, of ℤ_[p] U g • s (of ℤ_[p] U g⁻¹ • x)) = f x
  rw [map_sum]
  simp only [map_smul,hφs,he,← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul,
    Finset.sum_const,Finset.card_univ,hc,h]

omit [Fintype U] [Module.Free ℤ_[p] V] in
theorem restricted_power (f : Module.End (MonoidAlgebra ℤ_[p] U) V) (n : ℕ) (x : V) :
    ((f.restrictScalars ℤ_[p])^n : Module.End ℤ_[p] V) x = (f^n) x := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [pow_succ', pow_succ' f, Module.End.mul_apply, Module.End.mul_apply, h]
    rfl

def indecomposable {R H M : Type*} [CommRing R] [Group H] [AddCommGroup M] [Module R M]
    (ρ : H →* Module.End R M) : Prop :=
  ∀ X Y : Submodule R M, IsCompl X Y →
    (∀ h, X ≤ X.comap (ρ h)) → (∀ h, Y ≤ Y.comap (ρ h)) → X = ⊥ ∨ Y = ⊥

theorem no_idempotent {R H M : Type*} [CommRing R] [Group H] [AddCommGroup M] [Module R M]
    (ρ : H →* Module.End R M) (hind : indecomposable ρ)
    (e : Module.End R M) (he : e * e = e) (hc : ∀ h, Commute e (ρ h)) :
    e = 0 ∨ e = 1 := by
  have hX (h : H) : e.range ≤ e.range.comap (ρ h) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨ρ h x,DFunLike.congr_fun (hc h).eq x⟩
  have hY (h : H) : e.ker ≤ e.ker.comap (ρ h) := by
    intro x hx
    change e (ρ h x) = 0
    rw [← Module.End.mul_apply, (hc h).eq, Module.End.mul_apply, show e x = 0 from hx, map_zero]
  rcases hind _ _ (LinearMap.IsIdempotentElem.isCompl (f := e) he) hX hY with hx|hy
  · exact Or.inl (range_eq_bot.mp hx)
  · exact Or.inr (LinearMap.ext fun x => (ker_eq_bot.mp hy) (DFunLike.congr_fun he x))

theorem finite_nilpotence {A : Type*} [Ring A] [Finite A] (a : A)
    (h : ∀ n : ℕ, 0 < n → IsUnit (1 - a^n)) : IsNilpotent a := by
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (fun i : ℕ => Set.mem_univ (a^i))
  exact ⟨i, (h (j-i) (Nat.sub_pos_of_lt hij)).mul_right_eq_zero.mp
    (by rw [sub_mul,one_mul,← pow_add,Nat.sub_add_cancel hij.le,he,sub_self])⟩

theorem detect_automorphism {H : Type*} [Group H] [Module.Finite ℤ_[p] V]
    (ρ : H →* Module.End ℤ_[p] V)
    (hind : indecomposable ρ)
    (hc : Fintype.card U = p) (hn : ¬Module.Projective (MonoidAlgebra ℤ_[p] U) V)
    (f g : Module.End (MonoidAlgebra ℤ_[p] U) V)
    (hf : ∀ h, Commute (f.restrictScalars ℤ_[p] : Module.End ℤ_[p] V) (ρ h))
    {Y : Type*} [AddCommGroup Y] [Module (MonoidAlgebra ℤ_[p] U) Y]
    [Module.Projective (MonoidAlgebra ℤ_[p] U) Y]
    (i : V →ₗ[MonoidAlgebra ℤ_[p] U] Y) (j : Y →ₗ[MonoidAlgebra ℤ_[p] U] V)
    (h : ∀ x, j (i x) = x - g (f x)) :
    ∃ a : (Module.End ℤ_[p] V)ˣ, a.val = f.restrictScalars ℤ_[p] ∧
      ∀ h, Commute (↑a⁻¹ : Module.End ℤ_[p] V) (ρ h) := by
  rcases endomorphism_alternative ρ (no_idempotent ρ hind) _ hf with hu|⟨n,B,hB⟩
  · obtain ⟨a,ha⟩ := hu
    refine ⟨a,ha,fun k => ?_⟩
    have he := (hf k).eq
    rw [← ha] at he
    change (↑a⁻¹ : Module.End ℤ_[p] V) * ρ k = ρ k * ↑a⁻¹
    calc
      _ = (↑a⁻¹ : Module.End ℤ_[p] V) * (ρ k * ↑a) * ↑a⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [← he, Units.inv_mul_cancel_left]
  · exfalso
    apply hn
    let φ := Finsupp.linearCombination (MonoidAlgebra ℤ_[p] U) (id : V → V)
    have hφ : Function.Surjective φ := Finsupp.linearCombination_surjective _ Function.surjective_id
    obtain ⟨L,hL⟩ := divisible_lift hc (f^(n+1)) B (fun x => by
      rw [← restricted_power, hB]; rfl) φ hφ
    exact retract_of_power_lift f g i j h φ hφ _ L hL

end PrimeOrder
