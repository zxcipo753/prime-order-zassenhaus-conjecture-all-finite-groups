module
public import PrimeOrder.Boxes
public import PrimeOrder.CosetAction

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {H K I C R : Type} [Group H] [Group K]

theorem induced_offsets (k : K →* H) (hk : Injective k) :
    ∃ (A : Translations H K (H ⧸ k.range)) (o : H ⧸ k.range),
      (∀ u, A.perm (k u) o = o ∧ A.offset (k u) o = u) ∧
      ∀ u, k u ∈ Subgroup.center H →
        A.perm (k u) = Equiv.refl _ ∧ ∀ i, A.offset (k u) i = u := by
  let I := H ⧸ k.range
  let o : I := (1:H)
  let r (i : I) : H := if i = o then 1 else Quotient.out i
  have ro : r o = 1 := by simp [r]
  have hr (i : I) : (r i : H ⧸ k.range) = i := by
    by_cases e : i = o
    · subst i; rw [ro]
    · simpa only [r,ite_eq_right e] using (Quotient.out_eq' i)
  let σ (g : H) : Equiv.Perm I := MulAction.toPerm g
  have so : σ 1 = Equiv.refl _ := Equiv.ext fun i => one_smul H i
  have sm (g h : H) : σ (g*h) = (σ h).trans (σ g) := Equiv.ext fun i => mul_smul g h i
  have lift (g : H) (i : I) : ∃ u : K, r (σ g i) * k u = g * r i := by
    have e : (r (σ g i) : H ⧸ k.range) = (↑(g*r i) : H ⧸ k.range) := by
      rw [hr]
      change g • i = g • (r i : H ⧸ k.range)
      rw [hr]
    obtain ⟨u,h⟩ := QuotientGroup.eq.mp e
    exact ⟨u,by rw [h,mul_inv_cancel_left]⟩
  choose b hb using lift
  have uniq (g : H) (i : I) (v : K) (he : r (σ g i) * k v = g * r i) :
      b g i = v := hk (mul_left_cancel ((hb g i).trans he.symm))
  have h1 (i) : b 1 i = 1 := uniq _ _ _ (by simp [so])
  have hm (g h : H) (i) : b (g*h) i = b g (σ h i) * b h i :=
    uniq _ _ _ (by rw [sm,Equiv.trans_apply,map_mul,← mul_assoc,hb,mul_assoc,hb,mul_assoc])
  refine ⟨⟨σ,b,so,sm,h1,hm⟩,o,fun u => ?_,fun u hu => ?_⟩
  · have hs : σ (k u) o = o := by
      change (↑(k u*1) : H ⧸ k.range) = (↑(1:H) : H ⧸ k.range)
      rw [mul_one]
      exact QuotientGroup.eq.mpr (by simp only [mul_one]; exact k.range.inv_mem ⟨_,rfl⟩)
    exact ⟨hs,uniq _ _ _ (by rw [hs,ro,one_mul,mul_one])⟩
  · have he := Subgroup.mem_center_iff.mp hu
    have hs : σ (k u) = Equiv.refl I := by
      apply Equiv.ext
      intro i
      change k u • i = i
      conv => lhs; rw [← hr i]
      change (↑(k u*r i) : H ⧸ k.range) = i
      rw [← he,QuotientGroup.mk_mul_of_mem _ (show k u ∈ k.range from ⟨u,rfl⟩),hr]
    exact ⟨hs,fun i => uniq _ _ _ (by rw [hs,Equiv.refl_apply,he])⟩

variable [CommRing R] [Fintype I] [LinearOrder I] [Fintype C]

def boxAction (A : Translations H K I) (d : C → ℕ) (ρ : Representation R K (C → R))
    (h : ∀ k, changes d (ρ k) 0 0) : Representation R H ((I → C) → R) where
  toFun g := gradedPerm d (A.perm g) fun i => ρ (A.offset g i)
  map_one' := by simp only [A.perm_one,A.offset_one,map_one,perm_id]
  map_mul' g b := by
    rw [perm_comp _ _ _ _ (fun i => h _),A.perm_mul]
    simp only [A.offset_mul,map_mul]

theorem box_action_chain (A : Translations H K I) (d : C → ℕ) (ρ : Representation R K (C → R))
    (h : ∀ k, changes d (ρ k) 0 0) {D : Module.End R (C → R)}
    (hD : changes d D 0 1) (he : ∀ k x, ρ k (D x) = D (ρ k x)) (g : H) (x : (I → C) → R) :
    boxAction A d ρ h g (totalBoundary I d D x) = totalBoundary I d D (boxAction A d ρ h g x) :=
  perm_boundary _ _ (fun _ => h _) hD (fun _ => he _) x

end PrimeOrder
