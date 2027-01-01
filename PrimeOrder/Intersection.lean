module
public import PrimeOrder.CentralTheorem

@[expose] public section
noncomputable section
open LinearMap Finset Function
open scoped Classical
namespace PrimeOrder

variable {E T : Type} [Group E] [CommGroup T] [Fintype E] [Fintype T]
  {p : ℕ} [Fact p.Prime]

theorem intersection_factor (r : E →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (H H' : Subgroup E) (X : Lat ℤ_[p] H) (Y : Lat ℤ_[p] H')
    (Q : Subgroup H) (W : Subgroup H')
    (cq : Q ≤ Subgroup.center H) (cw : W ≤ Subgroup.center H')
    (hq : Nat.card Q = p) (hw : Nat.card W = p)
    (ix : indecomposable X.ρ) (iy : indecomposable Y.ρ)
    (hx : latProj (resLat X (r.comp H.subtype).ker.subtype))
    (hy : latProj (resLat Y (r.comp H'.subtype).ker.subtype))
    (nx : ¬latProj (resLat X Q.subtype)) (ny : ¬latProj (resLat Y W.subtype))
    (ne : Q.map H.subtype ≠ W.map H'.subtype) :
    let K := H ⊓ H'
    let k : K →* H := Subgroup.inclusion inf_le_left
    let l : K →* H' := Subgroup.inclusion inf_le_right
    ∀ f : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule,
      ∃ (m : ℕ)
        (i : (resLat Y l).ρ.asModule →ₗ[MonoidAlgebra ℤ_[p] K] (Fin m → MonoidAlgebra ℤ_[p] K))
        (j : (Fin m → MonoidAlgebra ℤ_[p] K) →ₗ[MonoidAlgebra ℤ_[p] K] (resLat X k).ρ.asModule),
        ∀ x, j (i x) = f x := by
  intro K k l
  have hk : Function.Injective k := fun _ _ e => Subtype.ext (congrArg (fun x : H => x.val) e)
  have hl : Function.Injective l := fun _ _ e => Subtype.ext (congrArg (fun x : H' => x.val) e)
  apply (lemma8 (r.comp H.subtype) t ht X hx ix Q cq hq nx).2 H' K k l hk hl (r.comp H'.subtype)
    rfl Y W cw hw hy iy ny
  intro hQ hW he
  apply ne
  calc
    Q.map H.subtype = ((Q.comap k).map k).map H.subtype := by rw [Subgroup.map_comap_eq_self hQ]
    _ = ((W.comap l).map l).map H'.subtype := by rw [Subgroup.map_map,Subgroup.map_map,he];rfl
    _ = W.map H'.subtype := by rw [Subgroup.map_comap_eq_self hW]

end PrimeOrder
