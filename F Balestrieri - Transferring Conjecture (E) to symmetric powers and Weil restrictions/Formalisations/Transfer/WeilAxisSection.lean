import Transfer.WeilAxisField

/-! # The coordinate section of a single Weil restriction

Over the finite splitting field E the adjunction decomposes into a
tuple of maps to X. Replace the coordinate corresponding to the
structure embedding K → E by the identity of X over E.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Axis

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    {T X R : Scheme.{0}} (q : R ⟶ space k) (p : X ⟶ space K)
    (ε : scalarExtension K q ⟶ X)

def atEmbedding (t : T ⟶ space E) (f : T ⟶ R) (hf : f ≫ q = t ≫ fieldExtensionMap E)
    (d : K →ₐ[k] E) : T ⟶ scalarExtension K q :=
  pullback.lift f (t ≫ fieldMap d) (by rw [Category.assoc,fieldMap_over,hf])

omit [CharZero k] [Algebra K E] [IsScalarTower k K E] in
theorem atEmbedding_fst (t : T ⟶ space E) (f : T ⟶ R)
    (hf : f ≫ q = t ≫ fieldExtensionMap E) (d : K →ₐ[k] E) :
    atEmbedding q t f hf d ≫ extensionProjection K q = f := pullback.lift_fst ..

omit [CharZero k] [Algebra K E] [IsScalarTower k K E] in
theorem atEmbedding_snd (t : T ⟶ space E) (f : T ⟶ R)
    (hf : f ≫ q = t ≫ fieldExtensionMap E) (d : K →ₐ[k] E) :
    atEmbedding q t f hf d ≫ extensionStructure K q = t ≫ fieldMap d := pullback.lift_snd ..

variable (E) in
structure Section where
  f : scalarExtension E p ⟶ R
  overBase : f ≫ q = extensionStructure E p ≫ fieldExtensionMap E
  fixed : atEmbedding q (extensionStructure E p) f overBase (IsScalarTower.toAlgHom k K E) ≫ ε =
    extensionProjection E p
  other : ∀ d : K →ₐ[k] E, d ≠ IsScalarTower.toAlgHom k K E → ∃ z : space E ⟶ X,
    z ≫ p = fieldMap d ∧
      atEmbedding q (extensionStructure E p) f overBase d ≫ ε = extensionStructure E p ≫ z

variable [Module.Finite k K] [Normal k E]

theorem component_at (t : T ⟶ space E) (f : T ⟶ R) (hf : f ≫ q = t ≫ fieldExtensionMap E)
    (d : K →ₐ[k] E) :
    component Axis.split t d ≫ relativeMap K q f hf = atEmbedding q t f hf d := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K q = _
    rw [Category.assoc,relativeMap_projection,component_projection_assoc]
    exact (atEmbedding_fst q t f hf d).symm
  · change (_ ≫ _) ≫ extensionStructure K q = _
    rw [Category.assoc,relativeMap_structure,component_structure,Axis.rho_eq]
    exact (atEmbedding_snd q t f hf d).symm

variable [NumberField K] {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)
local notation "e" => ProjectiveWeil.evaluation b p (i := j)

theorem section_exists (x : space E ⟶ ProjectiveWeil.gluedScheme b p (i := j))
    (hx : x ≫ W = fieldExtensionMap E) : Nonempty (Section E W p e) := by
  classical
  let t := extensionStructure E p
  let d₀ := IsScalarTower.toAlgHom k K E
  let y (d : K →ₐ[k] E) := atEmbedding W (𝟙 _) x (hx.trans (Category.id_comp _).symm) d ≫ e
  have hy (d : K →ₐ[k] E) : y d ≫ p = rho Axis.split d := by
    unfold y
    rw [Category.assoc,evaluation_over,atEmbedding_snd,Category.id_comp,Axis.rho_eq]
  let w (d : K →ₐ[k] E) : OverHom (t ≫ rho Axis.split d) p :=
    ⟨t ≫ y d,by rw [Category.assoc,hy]⟩
  let v : OverHom (t ≫ rho Axis.split d₀) p := ⟨extensionProjection E p,by
    rw [Axis.rho_eq]
    exact pullback.condition⟩
  let a := Function.update w d₀ v
  let u := (pointsEquiv b p (i := j) (t ≫ fieldExtensionMap (K := k) E)).trans
    (componentPoints Axis.split p t)
  let f := u.symm a
  have h (d : K →ₐ[k] E) : atEmbedding W t f.val f.property d ≫ e = (a d).val := by
    rw [← component_at,Category.assoc]
    exact congrArg Subtype.val (congrFun (u.apply_symm_apply a) d)
  refine ⟨⟨f.val,f.property,?_,?_⟩⟩
  · change atEmbedding W t f.val f.property d₀ ≫ e = _
    rw [h]
    unfold a
    rw [Function.update_self]
  · intro d hd
    refine ⟨y d,(hy d).trans (Axis.rho_eq d),?_⟩
    change atEmbedding W t f.val f.property d ≫ e = _
    rw [h]
    unfold a
    rw [Function.update_of_ne hd]

end Axis
end
end ConjectureE.Transfer.Weil.Kummer
