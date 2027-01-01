module
public import PrimeOrder.Ends

@[expose] public section
noncomputable section
open Function LinearMap
namespace PrimeOrder

universe u

theorem lemma7 {E : Type u} [Group E] [Finite E] {p : ℕ} [Fact p.Prime]
    (W J : Subgroup E) (hc : W ≤ Subgroup.center E) (hp : Nat.card W = p)
    (hd : Disjoint W J) :
    ∃ (n : ℕ) (M : ℕ → Type u) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module ℤ_[p] (M i))
      (ρ : ∀ i, Representation ℤ_[p] E (M i))
      (D : ∀ i, M (i+1) →ₗ[ℤ_[p]] M i)
      (j : ℤ_[p] →ₗ[ℤ_[p]] M (n+1)) (a : M 0 ≃ₗ[ℤ_[p]] ℤ_[p]) (s : ℤ_[p] →ₗ[ℤ_[p]] M 1),
      Even (n+1) ∧ 0 < n+1 ∧
      (∀ i ≤ n+1, Module.Finite ℤ_[p] (M i) ∧ Module.Free ℤ_[p] (M i)) ∧
      (∀ i ≤ n, Module.Free (MonoidAlgebra ℤ_[p] W)
        (Representation.asModule ((ρ (i+1)).comp W.subtype))) ∧
      Injective j ∧ LinearMap.range j = ker (D n) ∧
      (∀ i < n, LinearMap.range (D (i+1)) = ker (D i)) ∧ Surjective (D 0) ∧
      (∀ g x, ρ (n+1) g (j x) = j x) ∧ (∀ g x, a (ρ 0 g x) = a x) ∧
      (∀ i ≤ n, ∀ g x, D i (ρ (i+1) g x) = ρ i g (D i x)) ∧
      (∀ x, a (D 0 (s x)) = x) ∧ ∀ g ∈ J, ∀ x, ρ 1 g (s x) = s x := by
  classical
  let I := E ⧸ (W ⊔ J)
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite W
  let _ := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have cyc := isCyclic_of_prime_card hp
  let _ : CommGroup W := IsCyclic.commGroup
  obtain ⟨v,hv⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have card : orderOf v = Fintype.card W := by
    rw [← Nat.card_zpowers,hv,Subgroup.card_top,Nat.card_eq_fintype_card]
  obtain ⟨A,o,hw,hj⟩ := coset_translations W J hc hd
  let M (i : ℕ) := ↥(layer ℤ_[p] I (level (W := W)) i)
  let ρ : ∀ i, Representation ℤ_[p] E (M i) := layerAction ℤ_[p] A
  let D : ∀ i, M (i+1) →ₗ[ℤ_[p]] M i := boundary ℤ_[p] I v
  let s := vertexMap ℤ_[p] W o
  have hs (x : ℤ_[p]) : bottomEval ℤ_[p] I W (D 0 (s x)) = x := vertex_section v o x
  let a : M 0 ≃ₗ[ℤ_[p]] ℤ_[p] := LinearEquiv.ofBijective (bottomEval ℤ_[p] I W)
    ⟨bottom_injective,fun x => ⟨_,hs x⟩⟩
  have top (k : ℕ) (hk : k = Fintype.card I * 2) :
      ∃ j : ℤ_[p] →ₗ[ℤ_[p]] M k, Injective j ∧ (∀ g x, ρ k g (j x) = j x) ∧
      ∀ x : M k, totalBoundary I level (wheel ℤ_[p] v) x.val = 0 ↔ ∃ b, j b = x := by
    subst k
    refine ⟨injectTop ℤ_[p] I W,top_injective,top_fixed A,fun x => ?_⟩
    rw [tensor_top v card _ x.property]
    exact exists_congr fun b => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos (Fintype.card_pos_iff.mpr (show Nonempty I from ⟨o⟩)) (show 0 < 2 by decide)).ne'
  obtain ⟨j,hinj,hfix,hex⟩ := top (n+1) hn.symm
  refine ⟨n,M,fun _ => inferInstance,fun _ => inferInstance,ρ,D,j,a,s,?_,Nat.succ_pos _,
    fun i _ => ⟨inferInstance,layer_free _ _ _ _⟩,fun i _ => ?_,hinj,?_,?_,?_,hfix,
    bottom_fixed A,?_,hs,fun g hg => vertex_fixed A g o (hj g hg).1 (hj g hg).2⟩
  · rw [← Nat.succ_eq_add_one,← hn]; exact Nat.even_mul.mpr (Or.inr even_two)
  · exact layer_regular A W.subtype (by rw [← Nat.card_eq_fintype_card]; exact hp)
      hw (i+1) (Nat.succ_pos _)
  · ext x
    rw [mem_range,mem_ker,← hex]
    exact Submodule.coe_eq_zero (x := D n x)
  · intro i hi
    ext x
    rw [mem_range,mem_ker]
    have e := tensor_exact v card (i+1) (by omega) x.val x.property
    constructor
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (e.mpr ⟨y.val,y.property,rfl⟩)
    · intro h
      obtain ⟨y,hy,he⟩ := e.mp (congrArg Subtype.val h)
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  · exact fun x => ⟨s (a x),a.injective (hs _)⟩
  · exact fun _ _ g x => Subtype.ext (boundary_equivariant v A g x.val)

end PrimeOrder
