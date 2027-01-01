module
public import PrimeOrder.Difference
public import PrimeOrder.Periodic

@[expose] public section
noncomputable section
open LinearMap TensorProduct
namespace PrimeOrder

variable {R G K : Type} [CommRing R] [Group G] [Group K]
    {X Y Z U : Lat R G} {n m : ℕ}

abbrev Loop (R G : Type) [CommRing R] [Group G] (n : ℕ) :=
  Extension n (line R G) (line R G)

abbrev unitTensor (X : Lat R G) := diagLat (line R G) X

abbrev onLine {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) : R ⊗[R] M →ₗ[R] R ⊗[R] N :=
  TensorProduct.map LinearMap.id f

theorem line_reduce (X : Lat R G) :
    intertwines (unitTensor X) X (TensorProduct.lid R X.V).toLinearMap := by
  intro g z
  change TensorProduct.lid R X.V (TensorProduct.map LinearMap.id (X.ρ g) z) =
    X.ρ g (TensorProduct.lid R X.V z)
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add,hx,hy]

theorem line_insert (X : Lat R G) :
    intertwines X (unitTensor X) (TensorProduct.lid R X.V).symm.toLinearMap := by
  intro a x
  apply (TensorProduct.lid R X.V).injective
  have e := line_reduce X a ((TensorProduct.lid R X.V).symm x)
  simpa only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using e.symm

theorem on_line_comp {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    (onLine g).comp (onLine f) = onLine (g.comp f) := (TensorProduct.map_comp _ _ _ _).symm

theorem through_line {f g : X.V →ₗ[R] Y.V}
    (h : through (unitTensor X) (unitTensor Y) (onLine f - onLine g)) :
    through X Y (f-g) := by
  obtain ⟨P,i,j,hp,hi,hj,he⟩ := h
  refine ⟨P,i.comp (TensorProduct.lid R X.V).symm.toLinearMap,
    (TensorProduct.lid R Y.V).toLinearMap.comp j,hp,eqv_comp hi (line_insert X),
    eqv_comp (line_reduce Y) hj,fun x => ?_⟩
  rw [comp_apply,comp_apply,he]
  simp [onLine]

def compareAt (P A : Loop R G n) (X : Lat R G) (f : Module.End R X.V) : Prop :=
  links (tensorExt X P) (tensorExt X A) LinearMap.id (onLine f)

theorem compare_eqv {P A : Loop R G n} {f : Module.End R X.V}
    (h : compareAt P A X f) : intertwines X X f := by
  have hh := eqv_comp (line_reduce X) (eqv_comp (links_eqv h) (line_insert X))
  have e : (TensorProduct.lid R X.V).toLinearMap.comp
      ((onLine f).comp (TensorProduct.lid R X.V).symm.toLinearMap) = f := by
    apply LinearMap.ext
    intro x
    simp [onLine]
  rw [← e]
  exact hh

theorem as_line_map (f : (unitTensor X).V →ₗ[R] (unitTensor Y).V) :
    ∃ g : X.V →ₗ[R] Y.V, f = onLine g := by
  let g := (TensorProduct.lid R Y.V).toLinearMap.comp
    (f.comp (TensorProduct.lid R X.V).symm.toLinearMap)
  refine ⟨g,LinearMap.ext fun x => ?_⟩
  change f x = TensorProduct.map LinearMap.id g x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    apply (TensorProduct.lid R Y.V).injective
    rw [map_tmul,id_apply,TensorProduct.lid_tmul]
    change _ = a • (TensorProduct.lid R Y.V) (f ((TensorProduct.lid R X.V).symm b))
    rw [← map_smul,← map_smul,TensorProduct.lid_symm_apply,smul_tmul',smul_eq_mul,mul_one]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem compare_identity (P : Loop R G n) (X : Lat R G) : compareAt P P X 1 := by
  change links (tensorExt X P) (tensorExt X P) LinearMap.id (TensorProduct.map LinearMap.id LinearMap.id)
  rw [TensorProduct.map_id]
  exact links_id _

theorem compare_change {P A B : Loop R G n} {a : Module.End R X.V}
    (h : compareAt P A X a) (k : links A B LinearMap.id LinearMap.id) : compareAt P B X a := by
  have hh := links_tensor k (show intertwines X X LinearMap.id from fun _ _ => rfl)
  rw [TensorProduct.map_id] at hh
  exact links_comp h hh

theorem compare_restrict {P A : Loop R G n} {a : Module.End R X.V}
    (h : compareAt P A X a) (k : K →* G) :
    compareAt (resExt k P) (resExt k A) (resLat X k) a := by
  have hh := links_res k h
  rw [tensor_res,tensor_res] at hh
  exact hh

theorem compare_splice {P A : Loop R G n} {Q B : Loop R G m}
    {a b : Module.End R X.V} (h : compareAt P A X a) (k : compareAt Q B X b) :
    compareAt (splice Q P) (splice B A) X (b*a) := by
  have ha := links_tensor (links_id Q) (compare_eqv h)
  have hb := links_comp ha k
  rw [id_comp,on_line_comp] at hb
  unfold compareAt
  rw [tensor_splice,tensor_splice]
  exact links_splice h hb

def bottomSection {n : ℕ} {X Y : Lat R G} (A : Extension n X Y) : Prop :=
  Nat.casesOn (motive := fun k => ∀ {Y}, Extension k X Y → Prop) n
    (fun A => ∃ s : X.V →ₗ[R] A.M.V, intertwines X A.M s ∧ ∀ x, A.q (s x) = x)
    (fun _ _ A => ∃ s : X.V →ₗ[R] A.2.1.M.V, intertwines X A.2.1.M s ∧ ∀ x, A.2.1.q (s x) = x) A

theorem links_zero (A : Extension n X Y) (B : Extension n Z U) : links A B 0 0 := by
  have step {L M N D : Lat R G} (C : SES L M) (E : SES N D) : sq C E 0 0 :=
    ⟨0,fun _ _ => by simp,fun _ => by simp,fun _ => by simp⟩
  induction n generalizing X Z with
  | zero => exact step A B
  | succ n ih => exact ⟨0,step _ _,ih _ _⟩

theorem compare_section (P A : Loop R G n) (X : Lat R G) (h : bottomSection A) :
    compareAt P A X 0 := by
  have step {U V : Lat R G} (D : SES (line R G) U) (E : SES (line R G) V)
      (s : R →ₗ[R] E.M.V) (hs : intertwines (line R G) E.M s) (he : ∀ x, E.q (s x) = x) :
      sq (tensorSES D X) (tensorSES E X) LinearMap.id 0 := by
    have q : sq D E LinearMap.id 0 :=
      ⟨s.comp D.q,eqv_comp hs D.eqQ,fun _ => he _,fun y => by rw [comp_apply,ses_zero,map_zero,LinearMap.zero_apply,map_zero]⟩
    have hh := sq_tensor q (show intertwines X X LinearMap.id from fun _ _ => rfl)
    rw [TensorProduct.map_id] at hh
    simpa using hh
  unfold compareAt onLine
  have hz : TensorProduct.map (LinearMap.id (R := R) (M := R)) (0 : Module.End R X.V) = 0 := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => rw [map_add,hx,hy,map_add]
  rw [hz]
  cases n with
  | zero => obtain ⟨s,hs,he⟩ := h; exact step P A s hs he
  | succ n =>
    obtain ⟨s,hs,he⟩ := h
    exact ⟨0,step P.2.1 A.2.1 s hs he,links_zero _ _⟩

variable [Fintype G]

theorem compare_exists (P A : Loop R G n) (X : Lat R G)
    (hp : allProj (tensorExt X P)) : ∃ a, compareAt P A X a := by
  obtain ⟨l,hl⟩ := extension_lift _ (tensorExt X A) hp (show
    intertwines (unitTensor X) (unitTensor X) LinearMap.id from fun _ _ => rfl)
  obtain ⟨a,rfl⟩ := as_line_map (X := X) (Y := X) l
  exact ⟨a,hl⟩

theorem compare_unique {P A : Loop R G n} {a b : Module.End R X.V}
    (hp : allProj (tensorExt X P)) (ha : compareAt P A X a) (hb : compareAt P A X b) :
    through X X (a-b) := through_line (extension_agree hp ha hb)

theorem compare_natural {P A : Loop R G n} {a : Module.End R X.V} {b : Module.End R Y.V}
    (hp : allProj (tensorExt X P)) (ha : compareAt P A X a) (hb : compareAt P A Y b)
    {f : X.V →ₗ[R] Y.V} (hf : intertwines X Y f) :
    through X Y (f.comp a - b.comp f) := by
  have h := links_comp ha (links_tensor (links_id A) hf)
  have k := links_comp (links_tensor (links_id P) hf) hb
  rw [comp_id,on_line_comp] at h
  rw [id_comp,on_line_comp] at k
  exact through_line (extension_agree hp h k)

theorem compare_inverse {P A : Loop R G n} {a : Module.End R X.V}
    (hp : allProj (tensorExt X P)) (ht : allProj (tensorExt X A)) (ha : compareAt P A X a) :
    ∃ b : Module.End R X.V, intertwines X X b ∧ through X X (1-b*a) ∧ through X X (1-a*b) := by
  obtain ⟨b,hb⟩ := compare_exists A P X ht
  have h := links_comp ha hb
  have k := links_comp hb ha
  rw [id_comp,on_line_comp] at h k
  exact ⟨b,compare_eqv hb,compare_unique hp (compare_identity P X) h,
    compare_unique ht (compare_identity A X) k⟩

theorem compare_difference (A B : Loop R G n) :
    ∃ D : Loop R G n, ∀ (P : Loop R G n) (X : Lat R G), allProj (tensorExt X P) →
      ∃ a b, compareAt P A X a ∧ compareAt P B X b ∧ compareAt P D X (a-b) := by
  obtain ⟨C,D,h,k,l⟩ := baer_difference A B
  refine ⟨D,fun P X hp => ?_⟩
  have hi : intertwines X X LinearMap.id := fun _ _ => rfl
  obtain ⟨u,hu⟩ := extension_lift _ (tensorExt X C) hp
    (show intertwines (unitTensor X) (unitTensor X) LinearMap.id from fun _ _ => rfl)
  have ha := links_comp hu (links_tensor h hi)
  have hb := links_comp hu (links_tensor k hi)
  have hd := links_comp hu (links_tensor l hi)
  rw [TensorProduct.map_id,id_comp] at ha hb hd
  obtain ⟨a,ea⟩ := as_line_map (X := X) (Y := X) ((TensorProduct.map (fst R R R) LinearMap.id).comp u)
  obtain ⟨b,eb⟩ := as_line_map (X := X) (Y := X) ((TensorProduct.map (snd R R R) LinearMap.id).comp u)
  rw [ea] at ha
  rw [eb] at hb
  refine ⟨a,b,ha,hb,?_⟩
  have sub {M N U : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U]
      [Module R M] [Module R N] [Module R U] (f g : M →ₗ[R] N) (j : U →ₗ[R] U) :
      TensorProduct.map (f-g) j = TensorProduct.map f j - TensorProduct.map g j := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [sub_tmul]
    | add x y hx hy => rw [map_add,hx,hy,map_add]
  rw [sub,sub_comp,ea,eb] at hd
  have he : onLine (a-b) = onLine a - onLine b := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [onLine,tmul_sub]
    | add x y hx hy => rw [map_add,hx,hy,map_add]
  unfold compareAt
  rw [he]
  exact hd

end PrimeOrder
