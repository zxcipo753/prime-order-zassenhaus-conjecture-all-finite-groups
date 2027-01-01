module
public import PrimeOrder.Rules
public import PrimeOrder.SeparatingSequence

@[expose] public section
noncomputable section
open LinearMap Function
namespace PrimeOrder

variable {R G : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Group G]

/-- Cut a flat exact sequence at the images of its differentials. The construction
retains projectivity over W and any right-end section over J. -/
theorem cut_extension (W J : Subgroup G) (n : ℕ) (X Y : Lat R G)
    (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (ρ : ∀ i, Representation R G (M i)) (D : ∀ i, M (i+1) →ₗ[R] M i)
    (q : M 0 →ₗ[R] X.V) (j : Y.V →ₗ[R] M n)
    (hf : ∀ i ≤ n, Module.Finite R (M i) ∧ Module.Free R (M i))
    (hp : ∀ i ≤ n, Module.Projective (MonoidAlgebra R W) (Representation.asModule ((ρ i).comp W.subtype)))
    (hq : Surjective q) (hj : Injective j)
    (h₀ : ∀ e : n = 0, ∀ x, q x = 0 ↔ ∃ y, j y = cast (congrArg M e.symm) x)
    (h₁ : 0 < n → (D 0).range = q.ker)
    (h₂ : ∀ i, i+1 < n → (D (i+1)).range = (D i).ker)
    (h₃ : ∀ i, (e : i+1 = n) → cast (congrArg (fun l => Submodule R (M l)) e) (D i).ker = j.range)
    (eqQ : ∀ g x, q (ρ 0 g x) = X.ρ g (q x))
    (eqJ : ∀ g y, j (Y.ρ g y) = ρ n g (j y))
    (eqD : ∀ i < n, ∀ g x, D i (ρ (i+1) g x) = ρ i g (D i x)) :
    ∃ A : Extension n X Y, allProj (resExt W.subtype A) ∧
      ∀ s : X.V →ₗ[R] M 0, (∀ g ∈ J, ∀ x, s (X.ρ g x) = ρ 0 g (s x)) →
        (∀ x, q (s x) = x) → bottomSection (resExt J.subtype A) := by
  induction n generalizing X M with
  | zero =>
    have := (hf 0 le_rfl).1
    have := (hf 0 le_rfl).2
    let A : SES X Y := ⟨⟨M 0,ρ 0⟩,q,j,eqQ,eqJ,hq,hj,h₀ rfl⟩
    exact ⟨A,hp 0 le_rfl,fun s hs he => ⟨s,fun g => hs _ g.property,he⟩⟩
  | succ n ih =>
    have := (hf 0 (Nat.zero_le _)).1
    have := (hf 0 (Nat.zero_le _)).2
    let Z : Lat R G := ⟨q.ker,(ρ 0).subrepresentation q.ker (by
      intro g x hx
      change q (ρ 0 g x) = 0
      rw [eqQ,show q x = 0 from hx,map_zero])⟩
    let A : SES X Z := ⟨⟨M 0,ρ 0⟩,q,q.ker.subtype,eqQ,fun _ _ => rfl,hq,Subtype.val_injective,
      fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩⟩
    have he : (D 0).range = q.ker := h₁ (Nat.succ_pos _)
    let q' : M 1 →ₗ[R] Z.V := (D 0).codRestrict _ fun x => he.le ⟨x,rfl⟩
    have hq' : Surjective q' := by
      intro z
      obtain ⟨x,hx⟩ := he.ge z.property
      exact ⟨x,Subtype.ext hx⟩
    have hk : q'.ker = (D 0).ker := by ext x; exact Subtype.ext_iff
    obtain ⟨B,hb,_⟩ := ih Z (fun i => M (i+1)) (fun i => ρ (i+1)) (fun i => D (i+1)) q' j
      (fun i hi => hf (i+1) (by omega)) (fun i hi => hp (i+1) (by omega)) hq' hj
      (by
        intro e
        subst n
        intro x
        have h := h₃ 0 rfl
        change (D 0).ker = j.range at h
        change x ∈ q'.ker ↔ x ∈ j.range
        rw [hk,h])
      (fun hn => (h₂ 0 (by omega)).trans hk.symm)
      (fun i hi => h₂ (i+1) (by omega))
      (by
        intro i e
        subst n
        exact h₃ (i+1) rfl)
      (fun g x => Subtype.ext (eqD 0 (by omega) g x)) eqJ (fun i hi => eqD (i+1) (by omega))
    exact ⟨⟨Z,A,B⟩,⟨hp 0 (Nat.zero_le _),hb⟩,fun s hs he' => ⟨s,fun g => hs _ g.property,he'⟩⟩

theorem separating_extension {p : ℕ} [Fact p.Prime] [Finite G]
    (W J : Subgroup G) (hc : W ≤ Subgroup.center G) (hw : Nat.card W = p)
    (hd : Disjoint W J) :
    ∃ (k : ℕ) (A : Loop ℤ_[p] G (2*k+1)),
      allProj (resExt W.subtype A) ∧ bottomSection (resExt J.subtype A) := by
  obtain ⟨n,M,add,modu,ρ,D,j,a,s,he,_,hf,hp,hi,hj,hx,hq,ej,ea,ed,hs,es⟩ :=
    lemma7 W J hc hw hd
  let q := a.toLinearMap.comp (D 0)
  have hsur : Surjective q := a.surjective.comp hq
  have hk : q.ker = (D 0).ker := by
    ext x
    exact map_eq_zero_iff _ a.injective
  have hpos : 0 < n := by obtain ⟨m,hm⟩ := he; omega
  obtain ⟨A,hA,hB⟩ := cut_extension W J n (line ℤ_[p] G) (line ℤ_[p] G)
    (fun i => M (i+1)) (fun i => ρ (i+1)) (fun i => D (i+1)) q j
    (fun i h => hf (i+1) (by omega))
    (fun i h => by have := hp i h; infer_instance) hsur hi
    (by omega) (fun _ => (hx 0 hpos).trans hk.symm)
    (fun i h => hx (i+1) h)
    (by intro i e; subst n; exact hj.symm)
    (fun g x => by change a (D 0 (ρ 1 g x)) = a (D 0 x); rw [ed 0 (Nat.zero_le _) g x,ea])
    (fun g y => (ej g y).symm) (fun i h => ed (i+1) h)
  have hs' := hB s (fun g hg x => (es g hg x).symm) hs
  obtain ⟨m,hm⟩ := he
  have en : n = 2*(m-1)+1 := by omega
  exact ⟨m-1,en ▸ (show ∃ B : Loop ℤ_[p] G n,
    allProj (resExt W.subtype B) ∧ bottomSection (resExt J.subtype B) from ⟨A,hA,hs'⟩)⟩

end PrimeOrder
