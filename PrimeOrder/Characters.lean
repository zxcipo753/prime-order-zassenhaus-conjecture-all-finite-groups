module
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke

@[expose] public section

noncomputable section
open Representation Module
namespace PrimeOrder

variable {E V W : Type*} [Group E] [Fintype E] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ V] [Module ℚ W] {ρ : Representation ℚ E V} {σ : Representation ℚ E W}

theorem inner_inverse (F : ρ.IntertwiningMap σ) :
    ∃ G : σ.IntertwiningMap ρ, ∀ x, F (G (F x)) = F x := by
  have : NeZero (Nat.card E : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let f := IntertwiningMap.equivLinearMapAsModule ρ σ F
  obtain ⟨P,hP⟩ := MonoidAlgebra.Submodule.exists_isCompl f.ker
  obtain ⟨Q,hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl f.range
  let j := f.ker.quotientEquivOfIsCompl P hP
  let s := P.subtype.comp (j.toLinearMap.comp f.quotKerEquivRange.symm.toLinearMap)
  let g := s.comp (f.range.projectionOnto Q hQ)
  have hs (y : f.range) : f (s y) = y := by
    change f ↑(j (f.quotKerEquivRange.symm y)) = _
    rw [← LinearMap.quotKerEquivRange_apply_mk,
      ← Submodule.quotientEquivOfIsCompl_symm_apply f.ker P hP]
    change (f.quotKerEquivRange (j.symm (j _)) : σ.asModule) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hg (x : ρ.asModule) : f (g (f x)) = f x := by
    unfold g
    rw [LinearMap.comp_apply, hs, Submodule.projectionOnto_apply_of_mem_left hQ
      (LinearMap.mem_range_self f x)]
  exact ⟨(IntertwiningMap.equivLinearMapAsModule σ ρ).symm g, fun x => hg x⟩

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]

theorem hom_dimension (h : ρ.character = σ.character)
    {L : Type*} [AddCommGroup L] [Module ℚ L] [FiniteDimensional ℚ L]
    (τ : Representation ℚ E L) :
    finrank ℚ (τ.IntertwiningMap ρ) = finrank ℚ (τ.IntertwiningMap σ) := by
  have : Invertible (Nat.card E : ℚ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := ℚ)
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank, ← card_inv_mul_sum_char_mul_char_eq_finrank, h]

theorem character_isomorphism (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  classical
  have dim : finrank ℚ V = finrank ℚ W := by
    apply Nat.cast_injective (R := ℚ)
    rw [← char_one ρ, ← char_one σ, h]
  have ex : ∃ n : ℕ, ∃ F : ρ.IntertwiningMap σ, finrank ℚ F.toLinearMap.ker = n :=
    ⟨_,0,rfl⟩
  obtain ⟨F,hF⟩ := Nat.find_spec ex
  have minimal (L : ρ.IntertwiningMap σ) : finrank ℚ F.toLinearMap.ker ≤ finrank ℚ L.toLinearMap.ker :=
    hF.le.trans (Nat.find_min' ex ⟨L,rfl⟩)
  obtain ⟨G,hG⟩ := inner_inverse F
  let K := F.toLinearMap.ker
  have inv (g : E) : K ≤ K.comap (ρ g) := by
    intro x hx
    change F (ρ g x) = 0
    rw [F.isIntertwining, show F x = 0 from hx, map_zero]
  let τ := ρ.subrepresentation K inv
  let I : τ.IntertwiningMap ρ := ⟨K.subtype, fun _ => rfl⟩
  let P : ρ.IntertwiningMap τ :=
    { toLinearMap := (LinearMap.id - G.toLinearMap.comp F.toLinearMap).codRestrict K (by
        intro x
        change F (x - G (F x)) = 0
        rw [map_sub,hG,sub_self])
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ g x - G (F (ρ g x)) = ρ g (x - G (F x))
        rw [F.isIntertwining, G.isIntertwining, map_sub] }
  have hP (x : K) : P x = x := by
    apply Subtype.ext
    change (x : V) - G (F x) = x
    rw [show F x = 0 from x.property, map_zero, sub_zero]
  let T := IntertwiningMap.llcomp τ ρ σ F
  have surj : Function.Surjective T := by
    intro B
    let L := F + (B - F.comp (G.comp B)).comp P
    have he (x : V) : L x = F x + (B (P x) - F (G (B (P x)))) := rfl
    have sub : L.toLinearMap.ker ≤ K := by
      intro x hx
      have hy : F (G (L x)) = 0 := by rw [show L x = 0 from hx, map_zero, map_zero]
      rw [he, map_add, map_sub, map_add, map_sub, hG, hG, sub_self, add_zero] at hy
      exact hy
    have eq := Submodule.eq_of_le_of_finrank_le sub (minimal L)
    refine ⟨G.comp B, IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
    have hx : L x = 0 := show (x : V) ∈ L.toLinearMap.ker from eq.symm ▸ x.property
    rw [he, hP, show F x = 0 from x.property, zero_add] at hx
    exact (sub_eq_zero.mp hx).symm
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hom_dimension h τ)).mpr surj
  have hI : I = 0 := by
    apply inj
    rw [map_zero]
    exact IntertwiningMap.ext (LinearMap.ext fun x => x.property)
  have hf : Function.Injective F.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    exact DFunLike.congr_fun hI (⟨x,hx⟩ : K)
  exact ⟨F.ofBijective ⟨hf,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hf⟩⟩

end PrimeOrder
