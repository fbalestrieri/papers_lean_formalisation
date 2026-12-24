import ConjectureE.ComparisonTheory.OpenLineChart
import ConjectureE.ComparisonTheory.OpenLinePunctures
import ConjectureE.ComparisonTheory.TransferPoints

/-! # The puncture charts of an algebraic family of affine curves -/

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

namespace LineBundle

open ConjectureE.ComparisonTheory Lefschetz.Analytic Node.BundleLeray
variable {X Y S T B : Scheme.{0}} {p : B ⟶ Spec CField} {f : X ⟶ B}

variable (L : OpenLine p f)

abbrev projU := analyticMap (L.j ≫ L.a) (Category.assoc L.j L.a p)
abbrev projZ := analyticMap (L.z ≫ L.a) (p := p) rfl

def inclU : Pt (L.j ≫ L.a ≫ p) → Pt p × ℂ := coords L ∘ overMap L.j rfl
def inclZ : Pt ((L.z ≫ L.a) ≫ p) → Pt p × ℂ :=
  coords L ∘ overMap L.z (Category.assoc L.z L.a p).symm

theorem projU_eq (y : Pt (L.j ≫ L.a ≫ p)) :
    (inclU L y).1 = projU L y := by
  rw [inclU,Function.comp_apply,coords_fst]
  exact Subtype.ext (Category.assoc ..)

theorem projZ_eq (y : Pt ((L.z ≫ L.a) ≫ p)) :
    (inclZ L y).1 = projZ L y := by
  rw [inclZ,Function.comp_apply,coords_fst]
  exact Subtype.ext (Category.assoc ..)

theorem ranges : Set.range (inclU L) = (Set.range (inclZ L))ᶜ := by
  rw [inclU,inclZ,Set.range_comp,Set.range_comp,analytic_range,analytic_range,L.complement,
    Set.preimage_compl,Set.image_compl_eq (coords L).bijective]

theorem punctured [Smooth p] : LocalProduct (projU L) := by
  have hz : IsEmbedding (inclZ L) := (coords L).isEmbedding.comp
    (closed_embedding_over L.z (Category.assoc L.z L.a p).symm).isEmbedding
  refine Punctures.complement (projU L) (inclU L) ((coords L).isEmbedding.comp
    (open_embedding_over L.j (p := L.a ≫ p) rfl).isEmbedding)
    (projU_eq L) (p := projZ L) (w := fun z => (inclZ L z).2)
    (Covering.finite_etale (L.z ≫ L.a) p) (Transfer.finite_fibre (L.z ≫ L.a) p)
    hz.continuous.snd ?_ ?_
  · intro a b hab he
    exact hz.injective (Prod.ext ((projZ_eq L a).trans (hab.trans (projZ_eq L b).symm)) he)
  · intro b t
    rw [ranges,Set.mem_compl_iff]
    apply not_congr
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,(projZ_eq L z).symm.trans (congrArg Prod.fst hz),congrArg Prod.snd hz⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,Prod.ext ((projZ_eq L z).trans hz) he⟩

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
