module
public import PrimeOrder.TensorAction
public import PrimeOrder.Cyclic

@[expose] public section
noncomputable section
open Function Finset MonoidAlgebra Representation
namespace PrimeOrder

variable {W E I R : Type*} [CommGroup W] [Group E] [CommRing R] [Fintype I]

theorem layer_free (R I W : Type*) [CommRing R] [Fintype I] [Fintype W] (n : ℕ) :
    Module.Free R (layer R I (level (W := W)) n) := by
  let S := {t : I → Cell W // weight level t = n}
  let L := layer R I (level (W := W)) n
  let f : L →ₗ[R] (S → R) :=
    { toFun := fun x a => x.val a.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext t
      by_cases h : weight level t = n
      · exact congrFun he ⟨t,h⟩
      · rw [x.property t h,y.property t h]
    · intro y
      let z (t : I → Cell W) := if h : weight level t = n then y ⟨t,h⟩ else 0
      have hz : z ∈ L := fun t ht => by simp [z,ht]
      exact ⟨⟨z,hz⟩,funext fun t => by change z t.val = _; simp [z,t.property]⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f hf).symm

variable [LinearOrder I]

def layerAction (R : Type*) [CommRing R] (A : Translations E W I) (n : ℕ) :
    Representation R E (layer R I (level (W := W)) n) where
  toFun g := (signedAction R A g).restrict fun _ h => signed_degree A g h
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change signedAction R A 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change signedAction R A (g*h) x.val = signedAction R A g (signedAction R A h x.val)
    rw [map_mul]; rfl

open scoped Classical in
def labelOf (t : I → Cell W) : W :=
  if h : ∃ i, level (t i) ≠ 0 then
    match t h.choose with
    | none => 1
    | some (_,w) => w
  else 1

omit [LinearOrder I] in
theorem move_label (A : Translations E W I) (g : E) (w : W) (hσ : A.perm g = Equiv.refl _)
    (hk : ∀ i, A.offset g i = w) (t : I → Cell W) (ht : weight level t ≠ 0) :
    labelOf (move A g t) = w * labelOf t := by
  have hm : move A g t = fun i => translate w (t i) := by funext i; simp [move,hσ,hk]
  have eq : (fun i => level (move A g t i)) = fun i => level (t i) := by
    funext i; simpa only [hσ,Equiv.refl_apply] using level_move A g t i
  have h : ∃ i, level (t i) ≠ 0 := by
    by_contra! hn
    exact ht (sum_eq_zero fun i _ => hn i)
  let L (u : I → Cell W) (a : I → ℕ) : W :=
    if ha : ∃ i, a i ≠ 0 then
      match u ha.choose with
      | none => 1
      | some (_,z) => z
    else 1
  change L (move A g t) (fun i => level (move A g t i)) = w * L t (fun i => level (t i))
  rw [eq,hm]
  simp only [L,dite_eq_left h]
  have hz : level (t h.choose) ≠ 0 := h.choose_spec
  rcases he : t h.choose with _|⟨_,z⟩
  · exact (hz (by rw [he]; rfl)).elim
  · rfl

variable [Fintype W] {p : ℕ} [Fact p.Prime]

theorem layer_regular (A : Translations E W I) (ι : W →* E) (hc : Fintype.card W = p)
    (h : ∀ w, A.perm (ι w) = Equiv.refl _ ∧ ∀ i, A.offset (ι w) i = w)
    (n : ℕ) (hn : 0 < n) :
    Module.Free (MonoidAlgebra ℤ_[p] W)
      (Representation.asModule ((layerAction ℤ_[p] A n).comp ι)) := by
  classical
  let ρ : Representation ℤ_[p] W (layer ℤ_[p] I (level (W := W)) n) :=
    (layerAction ℤ_[p] A n).comp ι
  let V := ρ.asModule
  let e := ρ.asModuleEquiv
  let D : Module.End ℤ_[p] (layer ℤ_[p] I (level (W := W)) n) :=
    { toFun := fun x => ⟨fun t => if labelOf t = 1 then x.val t else 0,
        fun t ht => by simp [x.property t ht]⟩
      map_add' := by
        intro x y; apply Subtype.ext; funext t
        by_cases he : labelOf t = 1 <;> simp [he]
      map_smul' := by
        intro a x; apply Subtype.ext; funext t
        by_cases he : labelOf t = 1 <;> simp [he] }
  have hf := layer_free ℤ_[p] I W n
  have : Module.Free ℤ_[p] V := Module.Free.of_equiv e.symm
  apply projective_free (W := V) (b := 1) (hc.trans (pow_one _).symm)
  let P : Module.End ℤ_[p] V := (e.symm.toLinearMap.comp D).comp e.toLinearMap
  refine norm_unit_projective (R := ℤ_[p]) (U := W) (W := V) P ?_
  refine (show ∀ a : Module.End ℤ_[p] V, a = 1 → IsUnit a from fun a ha => ha.symm ▸ isUnit_one) _ ?_
  have es (w : W) (x : V) : e (of ℤ_[p] W w • x) = ρ w (e x) := by
    exact (ρ.asModuleEquiv_map_smul _ _).trans (by rw [Representation.asAlgebraHom_of])
  have ev (w : W) (x : layer ℤ_[p] I (level (W := W)) n) (t : I → Cell W) :
      (ρ w x).val t = x.val (move A (ι w⁻¹) t) := by
    change signedAction ℤ_[p] A (ι w) x.val t = _
    rw [signed_apply,← map_inv,(h _).1,crossing_identity]
    simp [paritySign]
  apply LinearMap.ext
  intro x
  apply e.injective
  rw [LinearMap.sum_apply,map_sum,Module.End.one_apply]
  simp only [P,conjugation_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,es,
    LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext t
  rw [Submodule.coe_sum,Finset.sum_apply]
  by_cases he : weight level t = n
  · have term (w : W) : (ρ w (D (ρ w⁻¹ (e x)))).val t =
        if w = labelOf t then (e x).val t else 0 := by
      rw [ev]
      change (if labelOf (move A (ι w⁻¹) t) = 1 then (ρ w⁻¹ (e x)).val (move A (ι w⁻¹) t)
        else 0) = _
      rw [ev,inv_inv,← move_mul,← map_mul,mul_inv_cancel,map_one,move_one,
        move_label A _ _ (h w⁻¹).1 (h w⁻¹).2 _ (he.trans_ne hn.ne'),inv_mul_eq_one]
    simp [term]
  · rw [(e x).property _ he]
    exact sum_eq_zero fun w _ => (ρ w (D (ρ w⁻¹ (e x)))).property _ he

end PrimeOrder
