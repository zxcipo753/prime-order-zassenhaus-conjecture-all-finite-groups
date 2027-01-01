module
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
noncomputable section
namespace PrimeOrder

structure Translations (E W I : Type*) [Group E] [Group W] where
  perm : E → Equiv.Perm I
  offset : E → I → W
  perm_one : perm 1 = Equiv.refl I
  perm_mul : ∀ g h, perm (g*h) = (perm h).trans (perm g)
  offset_one : ∀ i, offset 1 i = 1
  offset_mul : ∀ g h i, offset (g*h) i = offset g (perm h i) * offset h i

variable {E : Type*} [Group E]

theorem coset_translations (W J : Subgroup E) (hc : W ≤ Subgroup.center E)
    (hd : Disjoint W J) :
    ∃ (A : Translations E W (E ⧸ (W ⊔ J))) (i : E ⧸ (W ⊔ J)),
    (∀ w : W, A.perm w.val = Equiv.refl _ ∧ ∀ j, A.offset w.val j = w) ∧
    ∀ g ∈ J, A.perm g i = i ∧ A.offset g i = 1 := by
  classical
  have cen (w : W) (x : E) : x*w.val = w.val*x := Subgroup.mem_center_iff.mp (hc w.property) x
  let : W.Normal := ⟨fun w hw g => by rw [cen ⟨w,hw⟩ g,mul_inv_cancel_right]; exact hw⟩
  let K := W ⊔ J
  let I := E ⧸ K
  let o : I := (1 : E)
  let r (i : I) : E := if i = o then 1 else Quotient.out i
  have ro : r o = 1 := by simp [r]
  have hr (i : I) : (r i : E ⧸ K) = i := by
    by_cases e : i = o
    · subst i; rw [ro]
    · simpa only [r,ite_eq_right e] using (Quotient.out_eq' i)
  let σ (g : E) : Equiv.Perm I := MulAction.toPerm g
  have so : σ 1 = Equiv.refl _ := Equiv.ext fun i => one_smul E i
  have sm (g h : E) : σ (g*h) = (σ h).trans (σ g) := Equiv.ext fun i => mul_smul g h i
  have lift (g : E) (i : I) : ∃ w : W, ∃ j ∈ J, r (σ g i) * w.val * j = g * r i := by
    have e : (r (σ g i) : E ⧸ K) = (↑(g*r i) : E ⧸ K) := by
      rw [hr]
      change g • i = g • (r i : E ⧸ K)
      rw [hr]
    obtain ⟨w,hw,j,hj,h⟩ := Subgroup.mem_sup_of_normal_left.mp (QuotientGroup.eq.mp e)
    exact ⟨⟨w,hw⟩,j,hj,by rw [mul_assoc,h,mul_inv_cancel_left]⟩
  choose k hk using lift
  have uniq (g : E) (i : I) (w : W) (j : E) (hj : j ∈ J)
      (e : r (σ g i) * w.val * j = g * r i) : k g i = w := by
    obtain ⟨a,ha,he⟩ := hk g i
    have eq : (k g i).val * a = w.val*j := mul_left_cancel
      (by rw [← mul_assoc,he,← mul_assoc,e])
    have mem : w.val⁻¹ * (k g i).val ∈ J := by
      have heq : w.val⁻¹ * (k g i).val = j*a⁻¹ := by
        rw [← mul_inv_cancel_right (k g i).val a,eq,mul_assoc,inv_mul_cancel_left]
      rw [heq]; exact J.mul_mem hj (J.inv_mem ha)
    exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.disjoint_def.mp hd
      (W.mul_mem (W.inv_mem w.property) (k g i).property) mem)).symm
  have ko (i : I) : k 1 i = 1 :=
    uniq 1 i 1 1 J.one_mem (by simp [so])
  have km (g h : E) (i : I) : k (g*h) i = k g (σ h i) * k h i := by
    obtain ⟨a,ha,ea⟩ := hk g (σ h i)
    obtain ⟨b,hb,eb⟩ := hk h i
    apply uniq _ _ _ (a*b) (J.mul_mem ha hb)
    rw [sm g h,Equiv.trans_apply,Subgroup.coe_mul,mul_assoc g h,← eb,
      ← mul_assoc g,← mul_assoc g,← ea]
    simp only [mul_assoc]
    rw [← mul_assoc a,cen (k h i) a,mul_assoc]
  refine ⟨⟨σ,k,so,sm,ko,km⟩,o,fun w => ?_,fun g hg => ?_⟩
  · have hs : σ w.val = Equiv.refl I := by
      apply Equiv.ext
      intro i
      change w.val • i = i
      calc
        _ = w.val • (r i : E ⧸ K) := congrArg (w.val • ·) (hr i).symm
        _ = i := by
          change (↑(w.val*r i) : E ⧸ K) = _
          rw [← cen,QuotientGroup.mk_mul_of_mem _ (show w.val ∈ K from (show W ≤ K from le_sup_left) w.property),hr]
    exact ⟨hs,fun i => uniq w.val i w 1 J.one_mem (by rw [hs,Equiv.refl_apply,mul_one,cen])⟩
  · have hs : σ g o = o := by
      change (↑(g*1) : E ⧸ K) = (↑(1 : E) : E ⧸ K)
      apply QuotientGroup.eq.mpr
      simpa using (show g⁻¹ ∈ K from (show J ≤ K from le_sup_right) (J.inv_mem hg))
    exact ⟨hs,uniq g o 1 g hg (by simp [hs,ro])⟩

end PrimeOrder
