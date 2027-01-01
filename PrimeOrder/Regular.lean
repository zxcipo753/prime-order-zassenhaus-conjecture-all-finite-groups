module
public import PrimeOrder.Transport
public import PrimeOrder.Applications

@[expose] public section
noncomputable section
open LinearMap MonoidAlgebra Finset
open scoped Classical
namespace PrimeOrder

variable {p : ℕ} [Fact p.Prime] {G T : Type} [Group G] [Fintype G] [CommGroup T]

abbrev fullAction (p : ℕ) [Fact p.Prime] (f : T →* MonoidAlgebra ℤ G) :
    Lat ℤ_[p] (G × T) :=
  ⟨MonoidAlgebra ℤ_[p] G,
    { toFun z := mulLeftRight ℤ_[p]
        (of ℤ_[p] G z.1,mapRingHom G (Int.castRingHom ℤ_[p]) (f z.2))
      map_one' := by
        apply LinearMap.ext
        intro x
        change of ℤ_[p] G 1 * x * mapRingHom G (Int.castRingHom ℤ_[p]) (f 1) = x
        rw [map_one,map_one,map_one,one_mul,mul_one]
      map_mul' a b := by
        apply LinearMap.ext
        intro x
        simp only [Prod.fst_mul,Prod.snd_mul,Module.End.mul_apply,
          mulLeftRight_apply,map_mul,mul_assoc]
        rw [← map_mul,← map_mul,← map_mul,← map_mul,mul_comm a.2] }⟩

theorem full_left (f : T →* MonoidAlgebra ℤ G) (a : G) (x : MonoidAlgebra ℤ_[p] G) :
    (fullAction p f).ρ (a,1) x = of ℤ_[p] G a * x := by
  change of ℤ_[p] G a * x * mapRingHom G (Int.castRingHom ℤ_[p]) (f 1) = _
  rw [map_one,map_one,mul_one]

theorem full_fixed_coeff (f : T →* MonoidAlgebra ℤ G) (x : (invariants (fullAction p f)).V)
    (g : G) : (show MonoidAlgebra ℤ_[p] G from x.val).coeff g =
      (show MonoidAlgebra ℤ_[p] G from x.val).coeff 1 := by
  let y : MonoidAlgebra ℤ_[p] G := x.val
  have h : of ℤ_[p] G g⁻¹ * y = y := (full_left f _ _).symm.trans (x.property g⁻¹)
  have e := congrArg (fun w => w.coeff 1) h
  simpa [of_apply] using e

theorem full_fixed_action (f : T →* MonoidAlgebra ℤ G) (h : ∀ t, aug (f t) = 1)
    (t : T) (x : (invariants (fullAction p f)).V) : (invariants (fullAction p f)).ρ t x = x := by
  let y : MonoidAlgebra ℤ_[p] G := x.val
  have he (z : MonoidAlgebra ℤ G) :
      y * mapRingHom G (Int.castRingHom ℤ_[p]) z = ((aug z : ℤ) : ℤ_[p]) • y := by
    induction z using MonoidAlgebra.induction_on with
    | of a =>
      have hu : aug (of ℤ G a) = 1 := by simp [aug,of_apply,Finsupp.single_apply]
      rw [hu,Int.cast_one,one_smul]
      have hm : mapRingHom G (Int.castRingHom ℤ_[p]) (of ℤ G a) = of ℤ_[p] G a := by
        simp [of_apply]
      rw [hm,of_apply]
      ext g
      have hh (b : G) : y.coeff b = y.coeff 1 := full_fixed_coeff f x b
      simp [hh]
    | add a b ha hb =>
      have hu : aug (a+b) = aug a + aug b := by simp [aug,sum_add_distrib]
      rw [map_add,mul_add,ha,hb,hu,Int.cast_add,add_smul]
    | smul c a ha =>
      have hu : aug (c • a) = c * aug a := by simp only [aug,coeff_smul,Finsupp.smul_apply,smul_eq_mul,mul_sum]
      rw [hu,Int.cast_mul,mul_smul,← ha,← mul_smul_comm,map_zsmul,Int.cast_smul_eq_zsmul]
  apply Subtype.ext
  change of ℤ_[p] G 1 * y * mapRingHom G (Int.castRingHom ℤ_[p]) (f t) = y
  rw [map_one,one_mul,he,h,Int.cast_one,one_smul]

theorem full_fixed_line (p : ℕ) [Fact p.Prime] (f : T →* MonoidAlgebra ℤ G)
    (h : ∀ t, aug (f t) = 1) :
    Nonempty ((invariants (fullAction p f)).ρ.asModule ≃ₗ[MonoidAlgebra ℤ_[p] T]
      (line ℤ_[p] T).ρ.asModule) := by
  let M := fullAction p f
  let L := invariants M
  let a : L.V →ₗ[ℤ_[p]] ℤ_[p] := ((basis G ℤ_[p]).coord 1).comp
    (fixedSpace (M.ρ.comp (MonoidHom.inl G T))).subtype
  have ha : intertwines L (line ℤ_[p] T) a := by
    intro t x
    rw [full_fixed_action f h]
    rfl
  have hb : Function.Bijective a := by
    constructor
    · intro x y e
      apply Subtype.ext
      change (show MonoidAlgebra ℤ_[p] G from x.val) = y.val
      exact MonoidAlgebra.ext (Finsupp.ext fun g => (full_fixed_coeff f x g).trans
        (e.trans (full_fixed_coeff f y g).symm))
    · intro z
      let v : MonoidAlgebra ℤ_[p] G := ∑ a : G, single a z
      have hv (g : G) : M.ρ (g,1) v = v := by
        rw [full_left]
        unfold v
        rw [mul_sum]
        apply Fintype.sum_equiv (Equiv.mulLeft g)
        intro a
        simp [of_apply]
      refine ⟨⟨v,hv⟩,?_⟩
      change v.coeff 1 = z
      simp [v,coeff_sum,Finsupp.single_apply]
  exact ⟨LinearEquiv.ofBijective (groupMap ha) hb⟩

theorem full_projective (p : ℕ) [Fact p.Prime] (f : T →* MonoidAlgebra ℤ G) :
    latProj (resLat (fullAction p f) (MonoidHom.inl G T)) := by
  let X : Lat ℤ_[p] G := ⟨MonoidAlgebra ℤ_[p] G,Representation.leftRegular ℤ_[p] G⟩
  have hp : latProj X := by
    let e : X.ρ.asModule ≃ₗ[MonoidAlgebra ℤ_[p] G] MonoidAlgebra ℤ_[p] G :=
      Representation.ofMulActionSelfAsModuleEquiv
    exact Module.Projective.of_split e.toLinearMap e.symm.toLinearMap
      (LinearMap.ext fun x => e.symm_apply_apply x)
  have eq : resLat (fullAction p f) (MonoidHom.inl G T) = X := by
    have e : (fullAction p f).ρ.comp (MonoidHom.inl G T) = X.ρ := by
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro x
      rw [MonoidHom.comp_apply,MonoidHom.inl_apply,full_left]
      have u := Representation.asAlgebraHom_ofMulAction_smul_eq_mul (of ℤ_[p] G g) x
      rw [Representation.asAlgebraHom_of] at u
      exact u.symm
    exact congrArg (fun a : Representation ℤ_[p] G (MonoidAlgebra ℤ_[p] G) => Lat.mk (MonoidAlgebra ℤ_[p] G) a) e
  rw [eq]
  exact hp

variable [Fintype T]

theorem central_kernel (M : Lat ℤ_[p] (G × T))
    (h : latProj (resLat M (MonoidHom.inl G T))) (C : Subgroup G) :
    latProj (resLat (subgroupAction M C) (MonoidHom.snd C T).ker.subtype) := by
  let K := (MonoidHom.snd C T).ker
  let e : K ≃ C :=
    { toFun k := k.val.1
      invFun c := ⟨(c,1),rfl⟩
      left_inv k := Subtype.ext (Prod.ext rfl (show k.val.2 = 1 from k.property).symm)
      right_inv _ := rfl }
  obtain ⟨D,hD⟩ := (lat_norm _).mp (lat_restrict _ h C)
  apply (lat_norm _).mpr
  refine ⟨D,fun x => ?_⟩
  refine Eq.trans ?_ (hD x)
  apply Fintype.sum_equiv e
  intro k
  have hk : k.val.2 = 1 := k.property
  change M.ρ (k.val.1.val,k.val.2) (D (M.ρ (k.val.1.val⁻¹,k.val.2⁻¹) x)) =
    M.ρ (k.val.1.val,1) (D (M.ρ (k.val.1.val⁻¹,1) x))
  rw [hk,inv_one]

end PrimeOrder
