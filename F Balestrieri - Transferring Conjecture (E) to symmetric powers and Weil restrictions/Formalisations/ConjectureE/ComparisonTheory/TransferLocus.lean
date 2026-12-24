import ConjectureE.ComparisonTheory.TransferOpen
import ConjectureE.ComparisonTheory.TransferSingular

/-! # The regular locus of a finite complex scheme morphism -/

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
open ConjectureEGeometry.ZeroCycles

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System

theorem open_range_over (i : Y ⟶ X) [IsOpenImmersion i] (hi : i ≫ p = q) :
    Set.range (overMap i hi) = support ⁻¹' Set.range i := by
  subst q
  exact open_range i p

variable (f : Y ⟶ X) [IsFinite f] (j : S ⟶ X) [IsOpenImmersion j]
    [Etale (pullback.snd f j)] (p : X ⟶ Spec CField) [Smooth p]

theorem covering :
    IsCoveringMapOn (pointsAtMap f p (RingHom.id ℂ)) (Set.range (overMap j (p := p) rfl)) := by
  have he : pullback.fst f j ≫ f ≫ p = pullback.snd f j ≫ j ≫ p := by
    rw [← Category.assoc,pullback.condition,Category.assoc]
  refine Covering.transfer (open_embedding_over (pullback.fst f j) he)
    (open_embedding_over j (p := p) rfl) (Covering.finite_etale (pullback.snd f j) (j ≫ p))
    ?_ ?_
  · intro x
    apply Subtype.ext
    change (morphism x ≫ pullback.fst f j) ≫ f = (morphism x ≫ pullback.snd f j) ≫ j
    rw [Category.assoc,Category.assoc,pullback.condition]
  · rw [open_range j p,open_range_over _ he, Scheme.Pullback.range_fst]
    rfl

theorem regular_locus [AlgebraicGeometry.IsIntegral X] [Nonempty S] :
    FiniteMap.RegularLocus (pointsAtMap f p (RingHom.id ℂ)) (overMap j (p := p) rfl) :=
  ⟨overMap_continuous j (p := p) rfl,open_basis j p,(covering f j p).isLocalHomeomorphOn⟩

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
