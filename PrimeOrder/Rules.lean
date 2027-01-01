module
public import PrimeOrder.Classes

@[expose] public section
noncomputable section
open LinearMap
open scoped Classical
namespace PrimeOrder

variable {R G T : Type} [CommRing R] [Group G] [Fintype G]
    [CommGroup T] [Fintype T] {n : ℕ}

theorem lat_restrict (X : Lat R G) (h : latProj X) (K : Subgroup G) :
    latProj (resLat X K.subtype) := by
  obtain ⟨D,hD⟩ := (lat_norm X).mp h
  have h' : ∑ g : G, conjugation (X.ρ.toHomUnits g) D = 1 := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply,Module.End.one_apply]
    simp only [conjugation,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
      Module.End.mul_apply,← map_inv,MonoidHom.coe_toHomUnits,hD]
  obtain ⟨B,hB⟩ := coset_norm X.ρ.toHomUnits D h' K
  apply (lat_norm _).mpr
  refine ⟨B,fun x => ?_⟩
  have hbx := DFunLike.congr_fun hB x
  rw [LinearMap.sum_apply,Module.End.one_apply] at hbx
  simp only [conjugation,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    Module.End.mul_apply,← map_inv,MonoidHom.coe_toHomUnits] at hbx
  exact hbx

theorem projective_restrict_ext {X Y : Lat R G} (A : Extension n X Y)
    (h : allProj A) (K : Subgroup G) : allProj (resExt K.subtype A) := by
  induction n generalizing X with
  | zero => exact lat_restrict A.M h K
  | succ n ih => exact ⟨lat_restrict A.2.1.M h.1 K,ih _ h.2⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Comparison for a positive even number 2(n+1) of middle terms.
The product uses the literal splice of the two periodic references. -/
theorem lemma5 (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (n : ℕ) (A : Loop R G (2*n+1)) :
    let P := periodicRef R r t ht n
    (∀ X : Lat R G, latProj (resLat X r.ker.subtype) →
      allProj (tensorExt X P) ∧ (∃ a, compareAt P A X a) ∧ compareAt P P X 1 ∧
      (bottomSection A → compareAt P A X 0) ∧
      ∀ a, compareAt P A X a →
        intertwines X X a ∧
        (∀ b, compareAt P A X b → through X X (a-b)) ∧
        (∀ K : Subgroup G, allProj (tensorExt (resLat X K.subtype)
            (periodicRef R (r.comp K.subtype) t ht n)) ∧
          compareAt (periodicRef R (r.comp K.subtype) t ht n)
            (resExt K.subtype A) (resLat X K.subtype) a) ∧
        (∀ Y : Lat R G, latProj (resLat Y r.ker.subtype) →
          ∀ b, compareAt P A Y b → ∀ f, intertwines X Y f →
            through X Y (f.comp a - b.comp f)) ∧
        (∀ B, links A B LinearMap.id LinearMap.id → compareAt P B X a) ∧
        (allProj A → ∃ b : Module.End R X.V, intertwines X X b ∧
          through X X (1-b*a) ∧ through X X (1-a*b)) ∧
        (∀ (m : ℕ) (B : Loop R G (2*m+1)) b, compareAt (periodicRef R r t ht m) B X b →
          compareAt (splice (periodicRef R r t ht m) P) (splice B A) X (b*a))) ∧
    (∀ B : Loop R G (2*n+1), ∃ D : Loop R G (2*n+1),
      ∀ X : Lat R G, latProj (resLat X r.ker.subtype) →
        ∃ a b, compareAt P A X a ∧ compareAt P B X b ∧ compareAt P D X (a-b)) := by
  let P := periodicRef R r t ht n
  constructor
  · intro X hX
    have hp := periodic_projective r t ht X hX n
    refine ⟨hp,compare_exists P A X hp,compare_identity P X,compare_section P A X,
      fun a ha => ⟨compare_eqv ha,fun _ hb => compare_unique hp ha hb,fun K => ?_,
      fun _ _ _ hb _ hf => compare_natural hp ha hb hf,
      fun _ hk => compare_change ha hk,
      fun hk => compare_inverse hp (projective_tensor_ext X hk) ha,fun _ _ _ hb => compare_splice ha hb⟩⟩
    have e := projective_restrict_ext _ hp K
    have u := compare_restrict ha K.subtype
    rw [tensor_res,periodic_res] at e
    rw [periodic_res] at u
    exact ⟨e,u⟩
  · intro B
    obtain ⟨D,hD⟩ := compare_difference A B
    exact ⟨D,fun X hX => hD P X (periodic_projective r t ht X hX n)⟩

end PrimeOrder
