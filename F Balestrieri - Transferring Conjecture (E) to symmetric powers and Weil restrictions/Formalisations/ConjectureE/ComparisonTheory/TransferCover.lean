import ConjectureE.ComparisonTheory.TransferVanishing
import ConjectureE.GeometricCohomology.SplittingCover

/-! # A splitting cover labels every analytic sheet simultaneously -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System ConjectureE.ComparisonTheory
open Lefschetz.Analytic

open ConjectureE.EtaleScheme Node Node.Cohomology

variable (f : Y ⟶ X) [IsFinite f] (j : S ⟶ X) [Etale (pullback.snd f j)]
    (p : X ⟶ Spec CField) (D : EtaleScheme.Cover S)

abbrev restricted : EtaleScheme.Cover S :=
  ⟨pullback f j,pullback.snd f j⟩

abbrev Sheets := EtaleScheme.Points (restricted f j) D.p

abbrev branches (a : Sheets f j D) := a.val ≫ pullback.fst f j

theorem branches_over (a : Sheets f j D) : branches f j D a ≫ f = D.p ≫ j := by
  rw [branches,Category.assoc,pullback.condition,← Category.assoc]
  exact congrArg (· ≫ j) a.property

theorem branches_etale [IsOpenImmersion j] (a : Sheets f j D) : Etale (branches f j D a) := by
  haveI : Etale (a.val ≫ (restricted f j).p) := by rw [a.property]; infer_instance
  haveI := Etale.of_comp a.val (restricted f j).p
  unfold branches
  infer_instance

abbrev evaluated := sheet f j p D.p (branches f j D) (branches_over f j D)

theorem evaluated_injective [PreconnectedSpace D.X] (z : Pt (D.p ≫ j ≫ p)) :
    Function.Injective (evaluated f j p D z) := by
  intro a b hab
  apply Subtype.ext
  apply (restricted f j).eq_at_point a.property b.property (morphism z)
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact congrArg (fun u => morphism u.val) hab
  · rw [Category.assoc,Category.assoc]
    exact congrArg (morphism z ≫ ·) (a.property.trans b.property.symm)

theorem evaluated_surjective (h : (restricted f j).Splits D.p) (z : Pt (D.p ≫ j ≫ p)) :
    Function.Surjective (evaluated f j p D z) := by
  intro a
  have he : morphism a.val ≫ f = (morphism z ≫ D.p) ≫ j := by
    rw [Category.assoc]
    exact congrArg morphism (show pointsAtMap f p (RingHom.id ℂ) a.val =
      overMap (D.p ≫ j) (Category.assoc _ _ _) z from a.property)
  let v : EtaleScheme.Points (restricted f j) (morphism z ≫ D.p) :=
    ⟨pullback.lift _ _ he,pullback.lift_snd ..⟩
  obtain ⟨u,hu,hu'⟩ := h (morphism z) v
  refine ⟨⟨u,hu⟩,Subtype.ext (Subtype.ext ?_)⟩
  change morphism z ≫ u ≫ pullback.fst f j = morphism a.val
  rw [← Category.assoc,hu']
  exact pullback.lift_fst ..

theorem sheets_finite [PreconnectedSpace D.X] (z : Pt (D.p ≫ j ≫ p)) :
    Finite (Sheets f j D) := by
  haveI := (finite_fibre f p (overMap (D.p ≫ j) (Category.assoc _ _ _) z)).to_subtype
  exact Finite.of_injective _ (evaluated_injective f j p D z)

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
