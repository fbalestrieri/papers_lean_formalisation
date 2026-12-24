import ConjectureE.ComparisonTheory.ComparisonClass
import ConjectureE.ComparisonTheory.TransferLocus

/-! # Vanishing of the sum over all sheets of a split finite projection -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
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

open Node Node.Cohomology

variable {ι : Type} (f : Y ⟶ X) (j : S ⟶ X) (p : X ⟶ Spec CField)
    (t : T ⟶ S) (g : ι → (T ⟶ Y)) (e : ∀ i, g i ≫ f = t ≫ j)

include e in
theorem sheet_over (i : ι) : g i ≫ f ≫ p = t ≫ j ≫ p := by
  rw [← Category.assoc,e,Category.assoc]

def sheet (z : Pt (t ≫ j ≫ p)) (i : ι) :
    FiniteMap.Fibre (pointsAtMap f p (RingHom.id ℂ)) (overMap (t ≫ j) (Category.assoc _ _ _) z) :=
  ⟨overMap (g i) (sheet_over f j p t g e i) z,by
    apply Subtype.ext
    change (morphism z ≫ g i) ≫ f = morphism z ≫ t ≫ j
    rw [Category.assoc,e]⟩

/-- After a base change splitting a finite cover, the sum of the
pullbacks to all sheets factors through the cohomology of the full
base, including the branch locus. A contractible base makes the sum zero. -/
theorem sum_zero [Fintype ι] [IsFinite f] [IsAffine X]
    [IsOpenImmersion j] [Etale (pullback.snd f j)] [Nonempty S]
    [AlgebraicGeometry.IsIntegral X] [Smooth p] [ContractibleSpace (Pt p)]
    [Smooth (f ≫ p)] [IsAffine T] [Smooth (t ≫ j ≫ p)]
    (hb : ∀ z, Function.Bijective (sheet f j p t g e z))
    {K : Type} [CommRing K] (hk : 0 < k) (s : Singular (points (f ≫ p)) K k) :
    ∑ i, restrict (analyticMap (g i) (sheet_over f j p t g e i)) K k s = 0 := by
  haveI : IsAffine Y := isAffine_of_isAffineHom f
  haveI := Comparison.affine_sep p
  haveI := Comparison.affine_qc p
  haveI := Comparison.affine_sep (f ≫ p)
  haveI := Comparison.affine_qc (f ≫ p)
  haveI := Comparison.affine_sep (t ≫ j ≫ p)
  haveI := Comparison.affine_qc (t ≫ j ≫ p)
  haveI : T2Space (points p) := Comparison.hausdorff p
  haveI : T2Space (points (f ≫ p)) := Comparison.hausdorff _
  haveI : T2Space (points (t ≫ j ≫ p)) := Comparison.hausdorff _
  haveI : ParacompactSpace (points p) := Comparison.paracompact p
  haveI : ParacompactSpace (points (f ≫ p)) := Comparison.paracompact _
  haveI : ParacompactSpace (points (t ≫ j ≫ p)) := Comparison.paracompact _
  refine Godement.transfer_zero (X := points (f ≫ p)) (Y := points p)
    (T := points (t ≫ j ≫ p)) (finite_map f p) (regular_locus f j p)
    (Comparison.contractible_local _) (Comparison.contractible_local p)
    (Comparison.contractible_local _) (analyticMap (t ≫ j) (Category.assoc _ _ _))
    (fun i => analyticMap (g i) (sheet_over f j p t g e i))
    (fun i z => (sheet f j p t g e z i).property) ?_ hb hk s
  intro z
  exact ⟨overMap t (p := j ≫ p) rfl z,Subtype.ext (Category.assoc ..)⟩

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
