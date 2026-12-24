import ConjectureE.BrauerGeometry.TraceLargeUnits

/-! # Arithmetic descent of Brauer classes on a large open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open RootTrace Purity TopologicalSpace Configuration Third
variable {l n : ℕ}

abbrev geoMap (j : Y ⟶ X) (p : X ⟶ space k) : geometricSpace (j ≫ p) ⟶ geometricSpace p :=
  ZeroCycle.extendMap (AlgebraicClosure k) (j ≫ p) p j rfl

variable (j : Y ⟶ X) (p : X ⟶ space k)

theorem geoMap_fst :
    geoMap j p ≫ geometricProjection p = geometricProjection (j ≫ p) ≫ j :=
  ZeroCycle.extendMap_fst (AlgebraicClosure k) (j ≫ p) p j rfl

theorem geoMap_snd : geoMap j p ≫ geometricStructure p = geometricStructure (j ≫ p) :=
  ZeroCycle.extendMap_snd (AlgebraicClosure k) (j ≫ p) p j rfl

theorem geoMap_square :
    IsPullback (geoMap j p) (geometricProjection (j ≫ p)) (geometricProjection p) j :=
  ZeroCycle.extendMap_square (AlgebraicClosure k) (j ≫ p) p j rfl

theorem geoMap_galois (σ : Gal(AlgebraicClosure k/k)) :
    scalarAutomorphism (j ≫ p) σ ≫ geoMap j p =
      geoMap j p ≫ scalarAutomorphism p σ := by
  apply (geoSquare p).hom_ext
  · rw [Category.assoc,geoMap_fst,← Category.assoc,Category.assoc (geoMap j p),
      show scalarAutomorphism p σ ≫ geometricProjection p = geometricProjection p
        from scalarAutomorphism_projection ..,
      show scalarAutomorphism (j ≫ p) σ ≫ geometricProjection (j ≫ p) =
        geometricProjection _ from scalarAutomorphism_projection ..,geoMap_fst]
  rw [Category.assoc,geoMap_snd,structure_automorphism,Category.assoc (geoMap j p),
    structure_automorphism,← Category.assoc,geoMap_snd]

theorem invariant_of_restriction
    (hi : Function.Injective (rootsPullback (geoMap j p) n 2))
    (x : H Y n 2) (a : GeometricH2 p n)
    (ha : rootsPullback (geoMap j p) n 2 a = geomRestriction (j ≫ p) n x) :
    a ∈ invariantH2 p n := by
  intro σ
  apply hi
  change rootsPullback _ n 2 (rootsPullback (scalarAutomorphism p σ) n 2 a) = _
  rw [twice,← geoMap_galois,← twice,ha]
  exact rootsGaloisAction_fixes_restriction _ n 2 σ x

end
end ConjectureE.BrauerGeometry.Trace
