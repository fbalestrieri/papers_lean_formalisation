import ConjectureE.SheafLift.KummerTrace

/-! # Restriction from a finite flat scheme to a component -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

variable (j : S ⟶ X) (f : X ⟶ Y)

def along : etaleDirectImage f ⟶ etaleInverseImage j ⋙ etaleDirectImage (j ≫ f) where
  app A := (etaleDirectImage f).map ((etaleAdj j).unit.app A) ≫
    (directImageComp j f).hom.app ((etaleInverseImage j).obj A)
  naturality {A B} g := by
    have e : g ≫ (etaleAdj j).unit.app B = (etaleAdj j).unit.app A ≫
        (etaleDirectImage j).map ((etaleInverseImage j).map g) := (etaleAdj j).unit.naturality g
    rw [← Category.assoc,← Functor.map_comp,e,Functor.map_comp,Category.assoc,Category.assoc]
    exact congrArg ((etaleDirectImage f).map ((etaleAdj j).unit.app A) ≫ ·)
      ((directImageComp j f).hom.naturality _)

theorem along_app {A : Ab X} {B : Ab S} (g : (etaleInverseImage j).obj A ⟶ B) :
    (along j f).app A ≫ (etaleDirectImage (j ≫ f)).map g =
      (etaleDirectImage f).map ((etaleAdj j).homEquiv _ _ g) ≫ (directImageComp j f).hom.app B := by
  rw [Adjunction.homEquiv_unit,Functor.map_comp,Category.assoc]
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc,← (directImageComp j f).hom.naturality g]
  rfl

theorem along_source :
    constantDiagonal f Z ≫ (along j f).app _ =
      constantDiagonal (j ≫ f) Z ≫ (etaleDirectImage (j ≫ f)).map ((inverseImageConstant j).inv.app Z) := by
  apply (cancel_mono ((etaleDirectImage (j ≫ f)).map ((inverseImageConstant j).hom.app Z))).mp
  rw [Category.assoc,Category.assoc,← Functor.map_comp,Iso.inv_hom_id_app,
    (etaleDirectImage (j ≫ f)).map_id,Category.comp_id,along_app]
  simp only [constantDiagonal,transpose_inverseImageConstant]
  symm
  apply coefficientToDirect_comp
  intro U
  change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z
  simp

def component (n : ℕ) : (etaleDirectImage f).obj (μ X n) ⟶
    (etaleDirectImage (j ≫ f)).obj (μ S n) :=
  (etaleDirectImage f).map (direct j n) ≫ (directImageComp j f).hom.app _

theorem component_inc (n : ℕ) :
    component j f n ≫ (etaleDirectImage (j ≫ f)).map (kummerInclusion S n) =
      (etaleDirectImage f).map (kummerInclusion X n) ≫ componentUnits j f := by
  rw [component,Category.assoc,← (directImageComp j f).hom.naturality]
  change _ ≫ (etaleDirectImage f).map ((etaleDirectImage j).map _) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp,direct_inc,Functor.map_comp,Category.assoc]
  rfl

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    [IsFinite (j ≫ f)] [Flat (j ≫ f)] [LocallyOfFinitePresentation (j ≫ f)]

theorem transfer_component (N : (etaleDirectImage (j ≫ f)).obj (μ S n) ⟶ μ Y n)
    (b : H X n r) :
    transfer f (component j f n ≫ N) r b =
      transfer (j ≫ f) N r (rootsPullback j n r b) := by
  apply transport_ext_comp (etaleInverseImage j) (etaleDirectImage (j ≫ f)) (etaleDirectImage f)
    (along j f) b ((inverseImageConstant j).inv.app Z) (inverseImageRoots j n)
    (constantDiagonal _ Z) N (constantDiagonal _ Z) _ (along_source j f)
  rw [← Category.assoc,along_app]
  rfl

end
end ConjectureE.SheafLift.RootTrace
