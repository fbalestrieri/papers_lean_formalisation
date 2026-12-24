import ConjectureE.ComparisonTheory.OpenLineProduct
import ConjectureE.ComparisonTheory.CurvePunctures

/-! # Second cohomology on the analytic fibres of an open line -/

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

open Node.Direct Node.Cohomology

variable (L : OpenLine p f)

def fibreCoord (x : Pt p) (z : fibre (projU L) x) : ℂ := (inclU L z.val).2

theorem fibre_embedding (x : Pt p) : IsEmbedding (fibreCoord L x) := by
  have H : IsEmbedding (inclU L) := (coords L).isEmbedding.comp
    (open_embedding_over L.j (p := L.a ≫ p) rfl).isEmbedding
  have e : (fun t : ℂ => (x,t)) ∘ fibreCoord L x = inclU L ∘ Subtype.val := by
    funext z
    exact Prod.ext (((projU_eq L z.val).trans z.property).symm) rfl
  refine IsEmbedding.of_comp (H.continuous.comp continuous_subtype_val).snd
    (g := fun t : ℂ => (x,t)) (continuous_const.prodMk continuous_id) ?_
  rw [e]
  exact H.comp IsEmbedding.subtypeVal

theorem fibre_finite (x : Pt p) : (Set.range (fibreCoord L x))ᶜ.Finite := by
  refine ((Transfer.finite_fibre (L.z ≫ L.a) p x).image (fun z => (inclZ L z).2)).subset ?_
  intro t ht
  have hz : (x,t) ∈ Set.range (inclZ L) := by
    by_contra hn
    obtain ⟨u,hu⟩ : (x,t) ∈ Set.range (inclU L) := by rw [ranges]; exact hn
    exact ht ⟨⟨u,(projU_eq L u).symm.trans (congrArg Prod.fst hu)⟩,congrArg Prod.snd hu⟩
  obtain ⟨z,hz⟩ := hz
  exact ⟨z,(projZ_eq L z).symm.trans (congrArg Prod.fst hz),congrArg Prod.snd hz⟩

theorem covered_two [Smooth p] {q : X ⟶ Spec CField}
    (hv : L.w ≫ L.j ≫ L.a ≫ p = q) (he : f ≫ p = q)
    (x : Pt p) (K : Type) [CommRing K] :
    Subsingleton (Singular (fibre (analyticMap f he) x) K 2) := by
  subst q
  haveI : Smooth L.a := MorphismProperty.of_isPullback (P := @Smooth) L.cart.flip
    Curve.line_smooth
  have he' : analyticMap f he = analyticMap L.w (p := L.j ≫ L.a ≫ p) rfl ≫ projU L := by
    apply TopCat.ext
    intro z
    apply Subtype.ext
    change morphism z ≫ f = (morphism z ≫ L.w) ≫ L.j ≫ L.a
    rw [Category.assoc,L.eq]
  rw [he']
  exact Curve.covering_two
    ((Covering.finite_etale L.w (L.j ≫ L.a ≫ p)).restrictPreimage (projU L ⁻¹' {x}))
    (fibre_embedding L x) (fibre_finite L x) K

include L in
theorem fibre_two [Smooth p] (x : Pt p) (K : Type) [CommRing K] :
    Subsingleton (Singular (fibre (analyticMap f (show f ≫ p = f ≫ p from rfl)) x) K 2) := by
  apply covered_two L _ rfl
  rw [← Category.assoc L.j L.a p,← Category.assoc,L.eq]

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
