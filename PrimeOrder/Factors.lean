module
public import PrimeOrder.Joins

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {G K T : Type} [Group G] [Group K] [CommGroup T] [Fintype T]
  {m n p : ℕ} [Fact p.Prime] {X : Lat ℤ_[p] K}
  {r : K →* T} {t : T} {ht : ∀ x, x ∈ Subgroup.zpowers t}

omit [Fintype T] in
theorem map_on_line {f : Module.End ℤ_[p] X.V}
    (hf : intertwines (unitTensor X) (unitTensor X) (onLine f)) :
    intertwines X X f := by
  have hh := eqv_comp (line_reduce X) (eqv_comp hf (line_insert X))
  have e : (TensorProduct.lid ℤ_[p] X.V).toLinearMap.comp
      ((onLine f).comp (TensorProduct.lid ℤ_[p] X.V).symm.toLinearMap) = f := by
    apply LinearMap.ext
    intro x
    simp [onLine]
  exact e ▸ hh

variable [Fintype K]

omit [Fintype T] in
theorem comparison_prefix {Z : Lat ℤ_[p] K}
    {P A : Loop ℤ_[p] K n} {D : Loop ℤ_[p] K m}
    {U : Extension n (line ℤ_[p] K) Z} {V : Extension m Z (line ℤ_[p] K)}
    {a : Module.End ℤ_[p] X.V} (ha : compareAt P A X a)
    (hD : allProj (tensorExt X D)) {f : ℤ_[p] →ₗ[ℤ_[p]] Z.V}
    (hf : links A U LinearMap.id f) :
    ∃ c : Module.End ℤ_[p] X.V, intertwines X X c ∧
      compareAt (splice D P) (splice V U) X (c*a) := by
  have h := links_tensor hf (eqv_one X)
  change links (tensorExt X A) (tensorExt X U) (TensorProduct.map LinearMap.id LinearMap.id)
    (TensorProduct.map f (LinearMap.id : X.V →ₗ[ℤ_[p]] X.V)) at h
  rw [TensorProduct.map_id] at h
  obtain ⟨v,hv⟩ := extension_lift (tensorExt X D) (tensorExt X V) hD (links_eqv h)
  obtain ⟨c,rfl⟩ := as_line_map (X := X) (Y := X) v
  refine ⟨c,map_on_line (links_eqv hv),?_⟩
  have u := links_comp ha h
  have w := links_comp (links_tensor (links_id D) (compare_eqv ha)) hv
  rw [on_line_comp] at w
  unfold compareAt
  rw [tensor_splice,tensor_splice]
  exact links_splice u w

omit [Fintype T] in
theorem stable_product {P A : Loop ℤ_[p] K n} {D B : Loop ℤ_[p] K m}
    {a b c : Module.End ℤ_[p] X.V} (ha : compareAt P A X a)
    (hb : compareAt D B X b) (hp : allProj (tensorExt X P))
    (hd : allProj (tensorExt X D)) (hc : intertwines X X c)
    (h : compareAt D B X (c*a)) :
    st (compare_eqv hb) = st (compare_eqv ha) * st hc ∧
    st (compare_eqv hb) = st hc * st (compare_eqv ha) := by
  have h1 : st (compare_eqv hb) = st hc * st (compare_eqv ha) :=
    (st_agree hd hb h).trans (st_mul hc (compare_eqv ha))
  have e := compare_natural hp ha ha hc
  have h2 : st (eqv_mul hc (compare_eqv ha)) = st (eqv_mul (compare_eqv ha) hc) := stable_eq.mpr (through_factors
    (eqv_sub (eqv_mul hc (compare_eqv ha)) (eqv_mul (compare_eqv ha) hc)) e)
  rw [st_mul hc (compare_eqv ha),st_mul (compare_eqv ha) hc] at h2
  exact ⟨h1.trans h2,h1⟩

end PrimeOrder
