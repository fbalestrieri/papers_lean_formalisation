import ConjectureE.ComparisonTheory.EnlargeAdmissible

/-! # Finite generation of the geometric Picard group passes to retracts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift TopologicalSpace ChowFiniteOrder Divisor
open Hypersurface Cardinal NumberField ComparisonTheory.Enlarge GeometricCohomology SmoothDimension
open ZeroCycle Adelic Brauer Lifting
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

theorem retract (p : X ⟶ space k) (q : Y ⟶ space k)
    (f : X ⟶ Y) (hf : f ≫ q = p) (g : Y ⟶ X) (hg : g ≫ p = q) (e : f ≫ g = 𝟙 X)
    [Module.Finite ℤ (Pic.H (geometricSpace q))] :
    Module.Finite ℤ (Pic.H (geometricSpace p)) := by
  let L := AlgebraicClosure k
  let u := extendMap L p q f hf
  let v := extendMap L q p g hg
  have he : u ≫ v = 𝟙 _ := by
    apply pullback.hom_ext
    · change _ ≫ projection L p = _ ≫ projection L p
      rw [Category.assoc,extendMap_fst,← Category.assoc,extendMap_fst,Category.assoc,e,
        Category.comp_id,Category.id_comp]
    · change _ ≫ structureMap L p = _ ≫ structureMap L p
      rw [Category.assoc,extendMap_snd,extendMap_snd,Category.id_comp]
  apply Module.Finite.of_surjective (cohomologicalPullback u 1).toIntLinearMap
    (hM := ‹Module.Finite ℤ (Pic.H (geometricSpace q))›)
  intro x
  refine ⟨cohomologicalPullback v 1 x,?_⟩
  change cohomologicalPullback u 1 (cohomologicalPullback v 1 x) = _
  rw [← cohomologicalPullback_comp,he,cohomologicalPullback_id]

end
end ConjectureE.BrauerGeometry.Picard
