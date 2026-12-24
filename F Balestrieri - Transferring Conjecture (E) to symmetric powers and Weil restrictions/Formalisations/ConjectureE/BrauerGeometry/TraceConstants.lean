import ConjectureE.CurveMap.GeometricSquare
import ConjectureE.SheafLift.BrauerInjection

/-! # Algebraic constants of a geometrically integral function field -/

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

open ChowFiniteOrder
open scoped TensorProduct
variable [AlgebraicGeometry.IsIntegral X] (p : X ⟶ space k) [GeometricallyIntegral p]
    [Algebra k X.functionField] (e : spec (algebraMap k X.functionField) = genericMorphism X ≫ p)

include e

theorem integral_function_scalar (b : X.functionField) (h : _root_.IsIntegral k b) :
    ∃ t : k, algebraMap k X.functionField t = b := by
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty U := ⟨⟨_,hx⟩⟩
  let L := X.functionField
  let A := Γ(X,U)
  haveI := functionField_isFractionRing_of_isAffineOpen X U hu
  letI : Algebra k A := (Spec.preimage (hu.fromSpec ≫ p)).hom.toAlgebra
  have he : spec (algebraMap k A) = hu.fromSpec ≫ p := Spec.map_preimage _
  have hη : spec (algebraMap A L) ≫ hu.fromSpec = genericMorphism X :=
    hu.fromSpecStalk_eq_fromSpecStalk hx
  haveI : IsScalarTower k A L := by
    apply IsScalarTower.of_algebraMap_eq'
    have hm : spec (algebraMap k L) = spec ((algebraMap A L).comp (algebraMap k A)) := by
      rw [← spec_comp,he,← Category.assoc,hη,e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hm)
  let u := spec (algebraMap k L)
  let sq := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k L A)).flip
  haveI : AlgebraicGeometry.IsIntegral (pullback p u) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) L u
  let i := pullback.map (spec (algebraMap k A)) u p u hu.fromSpec (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans he) (by simp)
  haveI : IsOpenImmersion i := inferInstance
  haveI : Nonempty ↥(pullback (spec (algebraMap k A)) u) :=
    ⟨sq.isoPullback.hom (Classical.arbitrary (PrimeSpectrum (L ⊗[k] A)))⟩
  haveI := isIntegral_of_isOpenImmersion i
  haveI : IsDomain (L ⊗[k] A) := (affine_isIntegral_iff _).mp
    (AlgebraicGeometry.IsIntegral.of_isIso sq.isoPullback.inv)
  haveI := Ultra.fraction_square k A L
  exact Ultra.scalar_of_square h

theorem function_scalar (a : k) (b : X.functionField)
    (h : b ^ 2 = algebraMap k X.functionField a) :
    ∃ t : k, algebraMap k X.functionField t = b :=
  integral_function_scalar p e b (IsIntegral.of_pow (n := 2) (by decide)
    (by rw [h];exact isIntegral_algebraMap))

end
end ConjectureE.BrauerGeometry.Trace
