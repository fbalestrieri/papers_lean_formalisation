import ConjectureE.ComparisonTheory.TransferCover

/-! # A splitting system remains exhaustive after further étale restriction -/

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

theorem compare_indices {A B ι : Type} {m : A → B} {x y : B} (h : x = y)
    (u : ι → FiniteMap.Fibre m x) (v : ι → FiniteMap.Fibre m y)
    (he : ∀ i, (u i).val = (v i).val) (hv : Function.Bijective v) :
    Function.Bijective u := by
  subst y
  rwa [show u = v from funext fun i => Subtype.ext (he i)]

variable (f : Y ⟶ X) [IsFinite f] (j : S ⟶ X) [Etale (pullback.snd f j)]
    (p : X ⟶ Spec CField) (D : EtaleScheme.Cover S) (r : T ⟶ D.X)

theorem refined_over (i : Sheets f j D) : (r ≫ branches f j D i) ≫ f = (r ≫ D.p) ≫ j :=
  (Category.assoc ..).trans ((congrArg (r ≫ ·) (branches_over f j D i)).trans
    (Category.assoc ..).symm)

theorem refined_bijective [PreconnectedSpace D.X] (h : (restricted f j).Splits D.p)
    (z : Pt ((r ≫ D.p) ≫ j ≫ p)) :
    Function.Bijective (sheet f j p (r ≫ D.p) (fun i => r ≫ branches f j D i)
      (refined_over f j D r) z) := by
  let z' := overMap r (p := D.p ≫ j ≫ p) (Category.assoc ..).symm z
  have he : overMap ((r ≫ D.p) ≫ j) (Category.assoc ..) z =
      overMap (D.p ≫ j) (Category.assoc ..) z' := by
    apply Subtype.ext
    change morphism z ≫ (r ≫ D.p) ≫ j = (morphism z ≫ r) ≫ D.p ≫ j
    exact (congrArg (morphism z ≫ ·) (Category.assoc r D.p j)).trans (Category.assoc ..).symm
  exact compare_indices he _ (evaluated f j p D z')
    (fun _ => Subtype.ext (Category.assoc ..).symm)
    ⟨evaluated_injective f j p D z',evaluated_surjective f j p D h z'⟩

theorem support_distinct [PreconnectedSpace D.X] (z : Pt (D.p ≫ j ≫ p))
    {i a : Sheets f j D} (h : i ≠ a) :
    branches f j D i (support z) ≠ branches f j D a (support z) := by
  intro he
  exact h (evaluated_injective f j p D z (Subtype.ext (support_injective (f ≫ p) he)))

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
