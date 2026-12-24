import ConjectureE.SheafLift.ProductConeKummer
import ConjectureE.Weil.SplitEmbeddings

/-! # The geometric projection for a single embedding -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 280000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

@[reassoc] theorem fieldMap_over :
    fieldMap a ≫ fieldExtensionMap K = fieldExtensionMap (K := k) Ω := by
  unfold fieldMap fieldExtensionMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext a.comp_algebraMap)

def pointAt : scalarExtension Ω s ⟶ scalarExtension K s :=
  pullback.lift (extensionProjection Ω s) (extensionStructure Ω s ≫ fieldMap a)
    (by rw [Category.assoc,fieldMap_over]; exact pullback.condition)

@[reassoc] theorem pointAt_projection :
    pointAt s a ≫ extensionProjection K s = extensionProjection Ω s := pullback.lift_fst ..

@[reassoc] theorem pointAt_structure :
    pointAt s a ≫ extensionStructure K s = extensionStructure Ω s ≫ fieldMap a := pullback.lift_snd ..

abbrev factorSpace := pullback p (fieldMap a)
abbrev factorStructure := pullback.snd p (fieldMap a)
abbrev forgetFactor := pullback.fst p (fieldMap a)

def geometricProjection :
    scalarExtension Ω s ⟶ factorSpace p a :=
  pullback.lift (pointAt s a ≫ f) (extensionStructure Ω s)
    (by rw [Category.assoc,hf,pointAt_structure])

@[reassoc] theorem geometricProjection_fst :
    geometricProjection s p f hf a ≫ forgetFactor p a = pointAt s a ≫ f :=
  pullback.lift_fst ..

@[reassoc] theorem geometricProjection_snd :
    geometricProjection s p f hf a ≫ factorStructure p a = extensionStructure Ω s :=
  pullback.lift_snd ..

open WeilEvaluation

theorem relative_square {D S : Scheme.{0}} (q : D ⟶ space k)
    (u : S ⟶ space k) (g : S ⟶ D) (h : g ≫ q = u) :
    IsPullback (relativeMap K q g h) (extensionProjection K u)
      (extensionProjection K q) g := by
  subst u
  exact LocalBaseChange.isPullback_map K g q

variable [CharZero k] [Module.Finite k K] [IsAlgClosed Ω]

theorem component_at :
    ProjectiveWeil.component splitEmbeddings (extensionStructure Ω s) a ≫
      relativeMap K s (extensionProjection Ω s)
        (show extensionProjection Ω s ≫ s = extensionStructure Ω s ≫ fieldExtensionMap Ω from
          pullback.condition) = pointAt s a := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K s = _
    rw [Category.assoc,relativeMap_projection,ProjectiveWeil.component_projection_assoc]
    exact (pointAt_projection s a).symm
  · change (_ ≫ _) ≫ extensionStructure K s = _
    rw [Category.assoc,relativeMap_structure,ProjectiveWeil.component_structure,rho_eq]
    exact (pointAt_structure s a).symm

end
end ConjectureE.Weil
