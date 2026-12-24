import ConjectureE.GeometricModels.MarkedResolution
import ConjectureE.Disc.EffectiveRealization

/-! # The effective-cycle lifting property of the marked resolution -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.AuxiliaryProduct (projGrading)
namespace ConjectureE.GeometricModels
open ZeroCycle Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

open ConjectureEGeometry.AuxiliaryIncidence
variable {k σ : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)} [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {m : ℕ} {j : Fin m}

theorem MarkedResolution.embedded (M : MarkedResolution p i j) : Disc.Embedded M.diagram := by
  intro W a b hl hr
  let G := graphInChart p j M.s M.o M.ho
  let v := closureInProduct M.s p M.o G
  apply (cancel_mono v).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact hl
  · rw [Category.assoc,Category.assoc]
    exact hr

variable {F : Type} [Field F] [Algebra k F] [Nontrivial X]

omit [IsProper p] in
theorem nontrivial_extended (p : X ⟶ Spec (.of k)) (F : Type) [Field F] [Algebra k F] :
    Nontrivial (extended F p) := by
  letI : Surjective (toBase k F) := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Surjective (ZeroCycle.projection F p) :=
    inferInstanceAs (Surjective (pullback.fst p (toBase k F)))
  exact (ZeroCycle.projection F p).surjective.nontrivial

variable [CharZero k] [CharZero F] (hp : Variety p)

include hp in
theorem configuration_of_effective (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
    [IsClosedImmersion i] (j : Fin m)
    {z : ZeroCycle (extended F p)} (hz : z ∈ effective _) (hd : degree (structureMap F p) z = (m : ℤ)) :
    Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap F p)
  haveI := nontrivial_extended p F
  haveI : CharZero (Disc.Generic F) := Algebra.charZero_of_charZero F _
  obtain ⟨S⟩ := Disc.separate (structureMap F p) z
  have deg := (Disc.directSupport_degree F (Disc.Generic F) p S.genericSupport).trans
    ((S.generic_degree hz).trans hd)
  obtain ⟨y,_,_⟩ := exists_fixedConfiguration p (i := i) (Disc.Generic F) m j
    (Nat.zero_lt_of_lt j.isLt) _ deg
  exact ⟨y (IsLocalRing.closedPoint (Disc.Generic F))⟩

include hp in
/-- Multiplicities are allowed. The marked incidence fibre recovers the actual
cycle before passing to rational equivalence or taking congruences. -/
theorem MarkedResolution.realize_cycle (M : MarkedResolution p i j)
    {z : ZeroCycle (extended F p)} (hz : z ∈ effective _) (hd : degree (structureMap F p) z = (m : ℤ)) :
    Nonempty (Disc.Realization M.diagram z) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap F p)
  haveI := nontrivial_extended p F
  obtain ⟨a⟩ := configuration_of_effective hp i j hz hd
  exact Disc.realize_effective M.diagram i j M.chart M.embedded (M.rank a) hz hd

end
end ConjectureE.GeometricModels
