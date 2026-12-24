import ConjectureE.BrauerGeometry.QuotientProjectivity

/-! # Geometric integrality of symmetric powers by dominance and invariant charts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift
open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts ProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ ι : Type} [Field k] {X V T U Y Z S : Scheme.{0}} {m : ℕ}
    [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))

variable [IsClosedImmersion i] [Infinite k] (m : ℕ)

local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "π" => Symmetric.Atlas.unordered p (i := i) (Fin m)
local notation "s" => quotientStructure p (i := i) G

theorem ordered_integral (hp : Variety p) :
    GeometricallyIntegral (quotientStructure p (i := i) ε) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  exact (Symmetric.ordered_geometry (Symmetric.Atlas.ordered_product p (i := i) (ι := Fin m))).2

theorem reduced (hp : Variety p) : AlgebraicGeometry.IsReduced (globalQuotient p G (i := i)) := by
  haveI := ordered_integral p i m hp
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (quotientStructure p (i := i) ε)
  haveI h (U : ProjectiveChart i) : AlgebraicGeometry.IsReduced (chartObj p G U) := by
    let B := ProductAlgebra k (sections p U) (Fin m)
    haveI : _root_.IsReduced B := (affine_isReduced_iff (.of B)).mp
      (isReduced_of_isOpenImmersion (Symmetric.Atlas.coordChart p U (Fin m)))
    exact (affine_isReduced_iff _).mpr
      (isReduced_of_injective (fixedChart k (sections p U) G).val Subtype.val_injective)
  haveI (U : (chartCover p G (i := i)).I₀) :
      AlgebraicGeometry.IsReduced ((chartCover p G).X U) := h U
  exact AlgebraicGeometry.IsReduced.of_openCover _ (chartCover p G)

theorem integral (hp : Variety p) : GeometricallyIntegral s := by
  haveI := reduced p i m hp
  haveI := hp.smooth
  haveI : Surjective π := Symmetric.Atlas.unordered_surjective p
  haveI : IsDominant π := ⟨(π).surjective.denseRange⟩
  haveI : GeometricallyIntegral (π ≫ s) := by
    rw [Symmetric.Atlas.unordered,forgetGlobal_over]
    exact ordered_integral p i m hp
  exact CurveMap.geometric_descends s π

end
end ConjectureE.BrauerGeometry.Quotient
