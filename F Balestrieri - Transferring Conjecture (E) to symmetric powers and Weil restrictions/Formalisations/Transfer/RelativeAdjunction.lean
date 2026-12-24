import ConjectureEGeometry.WeilRepresentable

/-! # The Weil adjunction for an affine scheme over K

The parameter of a moving zero-cycle is an affine scheme finite over
the affine line. We need representability on all test schemes, including
the nonreduced fibres of the parameter.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles WeilEvaluation
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

abbrev extend (K : Type) [Field K] [Algebra k K] {s : S ⟶ Spec (.of k)}
    {t : T ⟶ Spec (.of k)} (a : OverHom s t) := extendOverHom K a

def special {p : Z ⟶ Spec (.of K)} {r : D ⟶ Spec (.of k)}
    (ε : OverHom (extensionStructure K r) p) {s : S ⟶ Spec (.of k)} (a : OverHom s r) :
    OverHom (extensionStructure K s) p := overComp (extend K a) ε

theorem special_natural {p : Z ⟶ Spec (.of K)} {r : D ⟶ Spec (.of k)}
    (ε : OverHom (extensionStructure K r) p) {s : S ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}
    (a : OverHom s t) (u : OverHom t r) :
    special ε (overComp a u) = overComp (extend K a) (special ε u) := by
  unfold special extend
  rw [extend_comp]
  exact Subtype.ext (Category.assoc ..)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι k K)
    (A : Type) [CommRing A] [Algebra K A]

abbrev counit : OverHom (extensionStructure K (scalarMap (k := k) (affineRing b A)))
    (scalarMap (k := K) A) := ⟨schemeEvaluation b A,schemeEvaluation_over b A⟩

theorem tensor_special {R : Type} [CommRing R] [Algebra k R]
    (f : affineRing b A →ₐ[k] R) :
    tensorForm (scalarMap (k := K) A) (special (counit b A) (specPoints f)) =
      specPoints (affinePoints b A f) := by
  let x := specPoints f
  have eq : (tensorSchemeIso (k := k) (K := K) R).hom ≫ (extend K x).val =
      tensorTest (K := K) x := by
    apply pullback.hom_ext
    · change (_ ≫ relativeMap K _ _ _) ≫ extensionProjection K _ = _
      rw [Category.assoc,relativeMap_projection]
      exact (pullback.lift_fst ..).symm
    · change (_ ≫ relativeMap K _ _ _) ≫ extensionStructure K _ = _
      rw [Category.assoc,relativeMap_structure]
      exact (tensorSchemeIso_snd (k := k) (K := K) (R := R)).trans (tensorTest_snd (K := K) x).symm
  apply Subtype.ext
  change _ ≫ (extend K x).val ≫ schemeEvaluation b A = _
  rw [← Category.assoc,eq]
  exact evaluation_tensorTest b f

theorem affine_bijective {R : Type} [CommRing R] (q : Spec (.of R) ⟶ Spec (.of k)) :
    Function.Bijective (special (counit b A) (s := q)) := by
  letI : Algebra k R := (Spec.preimage q).hom.toAlgebra
  have hq : q = scalarMap (k := k) R := (Spec.map_preimage q).symm
  rw [hq]
  constructor
  · intro x y he
    obtain ⟨f,rfl⟩ := specPoints.surjective x
    obtain ⟨g,rfl⟩ := specPoints.surjective y
    have e := congrArg (tensorForm (scalarMap (k := K) A)) he
    rw [tensor_special,tensor_special] at e
    exact congrArg specPoints ((affinePoints b A).injective (specPoints.injective e))
  intro z
  obtain ⟨w,hw⟩ := specPoints.surjective (tensorForm (scalarMap (k := K) A) z)
  refine ⟨specPoints ((affinePoints b A).symm w), tensorForm_injective _ ?_⟩
  rw [tensor_special,Equiv.apply_symm_apply,hw]

def localTest (s : S ⟶ Spec (.of k)) (a : T ⟶ S) : OverHom (a ≫ s) s := ⟨a,rfl⟩

theorem local_injective (s : S ⟶ Spec (.of k)) :
    Function.Injective (special (counit b A) (s := s)) := by
  intro x y he
  let C := S.affineCover
  apply Subtype.ext
  apply C.hom_ext
  intro j
  let a := localTest s (C.f j)
  have e : overComp a x = overComp a y := by
    apply (affine_bijective b A (C.f j ≫ s)).1
    rw [special_natural,special_natural,he]
  exact congrArg Subtype.val e

theorem local_surjective (s : S ⟶ Spec (.of k)) :
    Function.Surjective (special (counit b A) (s := s)) := by
  intro z
  let C := S.affineCover
  let a (j) := localTest s (C.f j)
  choose x hx using fun j => (affine_bijective b A (C.f j ≫ s)).2
    (overComp (extend K (a j)) z)
  have compat (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ (x i).val =
      pullback.snd _ _ ≫ (x j).val := by
    let d := pullback.fst (C.f i) (C.f j) ≫ C.f i ≫ s
    let l : OverHom d (C.f i ≫ s) := ⟨pullback.fst _ _,rfl⟩
    let r : OverHom d (C.f j ≫ s) := ⟨pullback.snd _ _, (pullback.condition_assoc s).symm⟩
    have h : overComp l (a i) = overComp r (a j) := Subtype.ext pullback.condition
    have he : overComp l (x i) = overComp r (x j) := by
      apply local_injective b A d
      rw [special_natural,special_natural,hx,hx]
      exact (special_natural z l (a i)).symm.trans
        ((congrArg (special z) h).trans (special_natural z r (a j)))
    exact congrArg Subtype.val he
  let g := C.glueMorphisms (fun i => (x i).val) compat
  have hg (i : C.I₀) : C.f i ≫ g = (x i).val := C.ι_glueMorphisms ..
  let u : OverHom s (scalarMap (k := k) (affineRing b A)) := ⟨g,by
    apply C.hom_ext
    intro i
    rw [← Category.assoc,hg,(x i).property]⟩
  refine ⟨u,Subtype.ext ?_⟩
  apply (Scheme.Pullback.openCoverOfLeft C s (fieldExtensionMap K)).hom_ext
  intro i
  have eq : (Scheme.Pullback.openCoverOfLeft C s (fieldExtensionMap K)).f i =
      (extend K (a i)).val := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (LocalBaseChange.map_projection K (C.f i) s).symm
    · rw [Scheme.Pullback.openCoverOfLeft_f, pullback.lift_snd, Category.comp_id]
      exact (LocalBaseChange.map_structure K (C.f i) s).symm
  rw [eq]
  have e : overComp (a i) u = x i := Subtype.ext (hg i)
  exact congrArg Subtype.val ((special_natural (counit b A) (a i) u).symm.trans
    ((congrArg (special (counit b A)) e).trans (hx i)))

/-- Representability, with evaluation written as a single morphism. -/
structure Restriction (k : Type) [Field k] [Algebra k K] (p : Z ⟶ Spec (.of K)) where
  obj : Scheme.{0}
  [affine : IsAffine obj]
  base : obj ⟶ Spec (.of k)
  eval : OverHom (extensionStructure K base) p
  represents : ∀ {S : Scheme.{0}} (s : S ⟶ Spec (.of k)),
    Function.Bijective (special eval (s := s))

attribute [instance] Restriction.affine

def restriction (p : Z ⟶ Spec (.of K)) [IsAffine Z] : Restriction k p := by
  let e := Z.isoSpec
  let B := Γ(Z,⊤)
  letI : Algebra K B := (Spec.preimage (e.inv ≫ p)).hom.toAlgebra
  have he : e.inv ≫ p = scalarMap (k := K) B := (Spec.map_preimage _).symm
  let u : OverHom (scalarMap (k := K) B) p := ⟨e.inv,he⟩
  let v : OverHom p (scalarMap (k := K) B) := ⟨e.hom,by rw [← he,e.hom_inv_id_assoc]⟩
  refine {
    obj := affineScheme b B
    base := scalarMap (k := k) (affineRing b B)
    eval := overComp (counit b B) u
    represents := ?_ }
  intro T t
  constructor
  · intro x y h
    apply local_injective b B t
    apply Subtype.ext
    apply (cancel_mono e.inv).mp
    dsimp only [special,overComp]; rw [Category.assoc,Category.assoc]
    exact congrArg Subtype.val h
  intro w
  obtain ⟨x,hx⟩ := local_surjective b B t (overComp w v)
  refine ⟨x,Subtype.ext ?_⟩
  change _ ≫ _ ≫ e.inv = _
  rw [← Category.assoc,show _ ≫ _ = w.val ≫ e.hom from congrArg Subtype.val hx,
    Category.assoc,e.hom_inv_id,Category.comp_id]

end ConjectureE.Transfer.Weil.Relative
