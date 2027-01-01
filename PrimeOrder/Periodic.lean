module
public import PrimeOrder.Extensions
public import PrimeOrder.Separation

@[expose] public section
noncomputable section
open LinearMap TensorProduct MonoidAlgebra Representation Finset
open scoped Classical
namespace PrimeOrder

variable {G T R : Type} [Group G] [CommGroup T] [Fintype T] [CommRing R]

abbrev orbitLat (R : Type) [CommRing R] (r : G →* T) : Lat R G :=
  ⟨MonoidAlgebra R T,(leftRegular R T).comp r⟩

theorem regular_tensor_projective [Fintype G] (r : G →* T) (X : Lat R G)
    (h : latProj (resLat X r.ker.subtype)) : latProj (diagLat (orbitLat R r) X) := by
  obtain ⟨D,hD⟩ := (lat_norm _).mp h
  let rep (t : T) := Quotient.out (t : T ⧸ r.range)
  let b := MonoidAlgebra.basis T R
  let f : Module.End R (MonoidAlgebra R T) :=
    b.constr R (fun t => if t = rep t then b t else 0)
  have hf (t : T) : f (b t) = if t = rep t then b t else 0 := b.constr_basis _ _ _
  have hb (g : G) (t : T) : (orbitLat R r).ρ g (b t) = b (r g * t) := by
    change leftRegular R T (r g) (single t 1) = single (r g * t) 1
    rw [leftRegular,ofMulAction_single]; rfl
  have hr (g : G) (t : T) : rep (r g * t) = rep t := by
    unfold rep
    rw [mul_comm,QuotientGroup.mk_mul_of_mem _ (show r g ∈ r.range from ⟨g,rfl⟩)]
  apply (lat_norm _).mpr
  let L := (diagLat (orbitLat R r) X).ρ
  let F := ∑ g : G, (L g).comp ((TensorProduct.map f D).comp (L g⁻¹))
  have ht (t : T) (x : X.V) : F (b t ⊗ₜ[R] x) = b t ⊗ₜ[R] x := by
    have hm : (rep t)⁻¹ * t ∈ r.range := QuotientGroup.eq.mp (Quotient.out_eq' _)
    obtain ⟨a,ha⟩ := hm
    have he (g : G) : r g⁻¹ * t = rep t ↔ r g = r a := by
      rw [map_inv,inv_mul_eq_iff_eq_mul,ha]
      rw [eq_inv_mul_iff_mul_eq,mul_comm (r g),eq_comm]
    let i (k : r.ker) := a*k.val
    have hi : Function.Injective i := fun _ _ h => Subtype.ext (mul_left_cancel h)
    let u (k : r.ker) := b t ⊗ₜ[R] X.ρ a (X.ρ k.val (D (X.ρ k.val⁻¹ (X.ρ a⁻¹ x))))
    have hu : ∑ k, u k = b t ⊗ₜ[R] x := by
      unfold u
      rw [← tmul_sum,← map_sum]
      have hdx : ∑ k : r.ker, X.ρ k.val (D (X.ρ k.val⁻¹ (X.ρ a⁻¹ x))) =
          X.ρ a⁻¹ x := hD _
      rw [hdx,Representation.self_inv_apply]
    unfold F
    rw [LinearMap.sum_apply]
    refine Eq.trans (Eq.symm (Fintype.sum_of_injective i hi u _ ?_ ?_)) hu
    · intro g hg
      have hn : r g⁻¹ * t ≠ rep t := by
        intro e
        have hmem : a⁻¹ * g ∈ r.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,(he g).mp e,inv_mul_cancel]
        exact hg ⟨⟨_,hmem⟩,mul_inv_cancel_left _ _⟩
      change L g (TensorProduct.map f D (TensorProduct.map ((orbitLat R r).ρ g⁻¹)
        (X.ρ g⁻¹) (b t ⊗ₜ[R] x))) = 0
      rw [map_tmul,hb,map_tmul,hf,hr,ite_eq_right hn,zero_tmul,map_zero]
    · intro k
      have hkey : r (i k)⁻¹ * t = rep t :=
        (he _).mpr (by unfold i; rw [map_mul,show r k.val = 1 from k.property,mul_one])
      change u k = TensorProduct.map ((orbitLat R r).ρ (i k)) (X.ρ (i k))
        (TensorProduct.map f D (TensorProduct.map ((orbitLat R r).ρ (i k)⁻¹)
          (X.ρ (i k)⁻¹) (b t ⊗ₜ[R] x)))
      rw [map_tmul,hb,map_tmul,hf,hr,ite_eq_left hkey,map_tmul,hb,map_inv,mul_inv_cancel_left]
      simp only [i,u,mul_inv_rev,map_mul,Module.End.mul_apply]
  refine ⟨TensorProduct.map f D,fun z => ?_⟩
  suffices F z = z by simpa only [F,LinearMap.sum_apply,comp_apply] using this
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul a x =>
    induction a using MonoidAlgebra.induction_on with
    | of t => exact ht t x
    | add a b ha hb => rw [add_tmul,map_add,ha,hb]
    | smul c a ha => rw [← smul_tmul',map_smul,ha]

variable [IsDomain R] [IsPrincipalIdealRing R]

abbrev augLat (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) : Lat R G :=
  ⟨(regularAug R T).ker,((orbitLat R r).ρ).subrepresentation (regularAug R T).ker
    (fun g x hx => (regularAug_fixed x (r g)).trans hx)⟩

def cyclePeriod (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) :
    Extension 1 (line R G) (line R G) := by
  have e := periodic_exact (R := R) t ht
  have hi := e.1
  have hj := e.2.1
  have hk := e.2.2.1
  have hq := e.2.2.2
  let d := leftRegular R T t - LinearMap.id
  have hd (z) : d z ∈ (regularAug R T).ker := by rw [← hk]; exact ⟨z,rfl⟩
  refine ⟨augLat R r,⟨orbitLat R r,regularAug R T,(regularAug R T).ker.subtype,
    fun g z => regularAug_fixed z (r g),fun _ _ => rfl,hq,Subtype.val_injective,?_⟩,
    ⟨orbitLat R r,d.codRestrict _ hd,normLine R T,?_,fun g z => (normLine_fixed z (r g)).symm,?_,hi,?_⟩⟩
  · intro x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  · intro g x
    apply Subtype.ext
    change d (leftRegular R T (r g) x) = leftRegular R T (r g) (d x)
    unfold d
    rw [LinearMap.sub_apply,id_apply,LinearMap.sub_apply,id_apply,map_sub,
      ← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm]
  · intro z
    have hz : z.val ∈ d.range := (show (regularAug R T).ker ≤ d.range from hk.ge) z.property
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Subtype.ext hx⟩
  · intro x
    change (⟨d x,hd x⟩ : (regularAug R T).ker) = 0 ↔ x ∈ (normLine R T).range
    rw [hj,mem_ker]
    exact Subtype.ext_iff

def periodicRef (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t) :
    (n : ℕ) → Extension (2*n+1) (line R G) (line R G)
  | 0 => cyclePeriod R r t ht
  | n+1 => splice (periodicRef R r t ht n) (cyclePeriod R r t ht)

theorem periodic_projective [Fintype G] (r : G →* T) (t : T) (ht : ∀ x, x ∈ Subgroup.zpowers t)
    (X : Lat R G) (h : latProj (resLat X r.ker.subtype)) (n : ℕ) :
    allProj (tensorExt X (periodicRef R r t ht n)) := by
  have hp := regular_tensor_projective r X h
  have h₀ : allProj (tensorExt X (cyclePeriod R r t ht)) := ⟨hp,hp⟩
  induction n with
  | zero => exact h₀
  | succ n ih => rw [periodicRef,tensor_splice]; exact projective_splice h₀ ih

theorem periodic_res {K : Type} [Group K] (k : K →* G) (r : G →* T) (t : T)
    (ht : ∀ x, x ∈ Subgroup.zpowers t) (n : ℕ) :
    resExt k (periodicRef R r t ht n) = periodicRef R (r.comp k) t ht n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [periodicRef,periodicRef]
    change (⟨_,(cyclePeriod R (r.comp k) t ht).2.1,_,(cyclePeriod R (r.comp k) t ht).2.2,
      resExt k (periodicRef R r t ht n)⟩ :
      Extension (2*(n+1)+1) (line R K) (line R K)) = _
    rw [ih]
    rfl

end PrimeOrder
