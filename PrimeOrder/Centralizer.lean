module
public import PrimeOrder.SelectedTrace
public import PrimeOrder.RankTrace
public import PrimeOrder.Comparison

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Finset
open scoped Classical
namespace PrimeOrder

variable {G T : Type*} [Group G] [CommGroup T] {p : ℕ} [hp : Fact p.Prime]

abbrev centralGroup (g : G) := Subgroup.centralizer ({g} : Set G)

def inversePoint (g : G) : centralGroup g :=
  ⟨g⁻¹,(centralGroup g).inv_mem (Subgroup.mem_centralizer_singleton_iff.mpr rfl)⟩

def padicAction (p : ℕ) [Fact p.Prime] (g : G) (f : T →* MonoidAlgebra ℤ G) :
    Representation ℤ_[p] (centralGroup g × T) (MonoidAlgebra ℤ_[p] G) where
  toFun z := mulLeftRight ℤ_[p]
    (of ℤ_[p] G z.1.val, mapRingHom G (Int.castRingHom ℤ_[p]) (f z.2))
  map_one' := by
    apply LinearMap.ext
    intro x
    change of ℤ_[p] G 1 * x * mapRingHom G (Int.castRingHom ℤ_[p]) (f 1) = x
    rw [map_one,map_one,map_one,one_mul,mul_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,Module.End.mul_apply,
      mulLeftRight_apply,map_mul,mul_assoc]
    rw [← map_mul,← map_mul,← map_mul,← map_mul,mul_comm a.2]

variable [Fintype G]

theorem central_card (g : G) : Fintype.card (centralGroup g) = centralSize g := by
  have h : (univ.filter fun a : G => a⁻¹*g*a = g) =
      univ.filter fun a : G => a ∈ centralGroup g := by
    ext a
    simp only [centralGroup,mem_filter,mem_univ,true_and,Subgroup.mem_centralizer_singleton_iff,
      mul_assoc,inv_mul_eq_iff_eq_mul]; exact eq_comm
  rw [centralSize,h]
  exact Fintype.card_subtype (fun a => a ∈ centralGroup g)

theorem padic_trace (g : G) (f : T →* MonoidAlgebra ℤ G) (s : centralGroup g) (x : T) :
    trace ℤ_[p] _ (padicAction p g f (s,x)) =
      (trace ℤ _ (action s.val⁻¹ (f x)) : ℤ_[p]) := by
  have h : padicAction p g f (s,x) =
      action s.val⁻¹ (mapRingHom G (Int.castRingHom ℤ_[p]) (f x)) := by
    rw [action,inv_inv]; rfl
  rw [h,trace_action,trace_action]
  simp [epsilon,coeff_mapRingHom]

variable [Fintype T]

theorem diagonal_residue (g : G) (s : centralGroup g) (x : T) (m : ℕ) :
    (inversePoint g,x^m) ∈ Subgroup.zpowers (s,x) ↔
    ∃ i : ℕ, i % orderOf x = m % orderOf x ∧ (s.val⁻¹)^i = g := by
  rw [← mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨i,h⟩
    change (s,x)^i = (inversePoint g,x^m) at h
    rw [Prod.pow_mk,Prod.mk.injEq] at h
    refine ⟨i,pow_eq_pow_iff_modEq.mp h.2,?_⟩
    rw [inv_pow,← Subgroup.coe_pow,h.1]; exact inv_inv _
  · rintro ⟨i,hi,he⟩
    refine ⟨i,?_⟩
    change (s,x)^i = _
    rw [Prod.pow_mk,Prod.mk.injEq]
    refine ⟨Subtype.ext ?_,pow_eq_pow_iff_modEq.mpr hi⟩
    rw [Subgroup.coe_pow]
    rw [inv_pow] at he
    exact inv_eq_iff_eq_inv.mp he

theorem diagonal_padic (g : G) (f : T →* MonoidAlgebra ℤ G) (x : T) (m : ℕ) :
    (∑ s : centralGroup g, if (inversePoint g,x^m) ∈ Subgroup.zpowers (s,x)
      then trace ℤ_[p] _ (padicAction p g f (s,x)) else 0) =
    (diagonalTrace g m (orderOf x) (f x) : ℤ_[p]) := by
  unfold diagonalTrace
  rw [← sum_filter,← sum_filter,Int.cast_sum]
  apply sum_bij (fun s _ => s.val⁻¹)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,(diagonal_residue _ _ _ _).mp (mem_filter.mp hs).2⟩
  · intro a _ b _ h
    exact Subtype.ext (inv_injective h)
  · intro b hb
    obtain ⟨i,hi,he⟩ := (mem_filter.mp hb).2
    have h : b ∈ centralGroup g := Subgroup.mem_centralizer_singleton_iff.mpr
      (by rw [← he]; exact (Commute.self_pow b i).eq)
    let a : centralGroup g := ⟨b⁻¹,(centralGroup g).inv_mem h⟩
    have ha : a.val⁻¹ = b := inv_inv b
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,(diagonal_residue _ _ _ _).mpr ?_⟩,ha⟩
    exact ⟨i,hi,by rw [ha,he]⟩
  · exact fun s _ => padic_trace g f s x

end PrimeOrder
