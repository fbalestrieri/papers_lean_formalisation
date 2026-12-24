import Transfer.SymmetricRetract
import Transfer.SymmetricSquareKummer
import Transfer.SymmetricModels

/-! # Lemma 3.3(i) in positive dimension

In dimension one the diagonals are divisors. We apply the comparison
in dimension at least two to the self-product, then descend surjectivity
along the diagonal section of the first projection.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricTrace
open Adelic ZeroCycle GeometricModels BrauerGeometry.Trace SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {p : X ⟶ space k}
    [IsProper p] {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
    [IsClosedImmersion i] {m d : ℕ} {l : Fin m}

/-- The trace modulo constants is bijective after any finite extension
when the source has positive dimension and first Kummer cohomology vanishes. -/
theorem trace_positive_over (M : MarkedResolution p i l) (hp : Variety p)
    (hz : FirstZeros p) (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme)
    [SmoothOfRelativeDimension d p] (hd : 1 ≤ d)
    (L : Type) [Field L] [Algebra k L] [Module.Finite k L] [ConnectedSpace (extended L M.s)] :
    Function.Bijective (M.diagram.extend L).traceModulo := by
  by_cases high : 2 ≤ d
  · exact trace_bijective_over M hp hz hw high L
  haveI : NumberField L := NumberField.of_module_finite k L
  haveI : Nonempty (Fin m) := ⟨l⟩
  refine ⟨?_,(M.diagram.extend L).generates_iff.mp ?_⟩
  · obtain ⟨W,t,D,o,_,ho,_,h⟩ := M.transfer_over hp hw L
    exact trace_injective D (ProjectiveSpace.variety_extension p hp (toBase k L))
      (Symmetric.first_extend hz) ho h
  let v := pullback.fst p p
  let r := v ≫ p
  have hr : Variety r := square_variety hp
  haveI := hr.proper r
  haveI := hr.integral r
  haveI : SmoothOfRelativeDimension d v :=
    SmoothDimension.dimension_on_pullback (IsPullback.of_hasPullback p p).flip
      (inferInstance : SmoothOfRelativeDimension d p)
  haveI : SmoothOfRelativeDimension (d+d) r := smoothOfRelativeDimension_comp d d v p
  have hd' : 2 ≤ d+d := by omega
  have ht := dimension_two (p := r) hd'
  obtain ⟨_,j,_,_⟩ := hr.projective
  have hw' := configuration_nonempty_of_positive (i := j) hr
    (le_trans (by norm_num) ht) (show 1 ≤ m from (Nat.zero_le _).trans_lt l.isLt)
  obtain ⟨N⟩ := BrauerGeometry.Incidence.nonempty r j l hr hw' BrauerGeometry.Resolution.strong
  have hz' : FirstZeros r := first_square hp hz
  haveI : IsIntegral (extended L N.s) :=
    (ProjectiveSpace.variety_extension N.s N.variety (toBase k L)).integral _
  have hinv := trace_bijective_over N hr hz' hw' hd' L
  exact retract_generation_over M N hp hr hw hw' v rfl (pullback.diagonal p)
    (pullback.diagonal_fst p) hz' L ((N.diagram.extend L).generates_iff.mpr hinv.surjective)

end
end ConjectureE.Transfer.SymmetricTrace
