import ConjectureE.ComparisonTheory.OpenLine
import ConjectureE.ComparisonTheory.CurveAffineTwo

/-! # Analytic coordinates for a relative affine line -/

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

open ConjectureE.ComparisonTheory Lefschetz.Analytic
variable {X Y S T B : Scheme.{0}} {p : B ⟶ Spec CField} {f : X ⟶ B}

theorem analytic_range {q : Y ⟶ Spec CField} (i : Y ⟶ B) [LocallyOfFiniteType i]
    (hi : i ≫ p = q) :
    Set.range (overMap i hi) = support ⁻¹' Set.range i := by
  subst q
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨support y,rfl⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,-,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := morphism x)
      y (IsLocalRing.closedPoint ℂ) hy
    haveI : Nonempty (pullback i (morphism x) : Scheme.{0}) := ⟨z⟩
    obtain ⟨a,ha,_⟩ := point_in (pullback.snd i (morphism x)) isOpen_univ.isLocallyClosed
      Set.univ_nonempty
    have he : a ≫ pullback.fst i (morphism x) ≫ i = morphism x := by
      rw [pullback.condition,← Category.assoc,
        show a ≫ pullback.snd i (morphism x) = 𝟙 _ from ha.trans sp_id,Category.id_comp]
    refine ⟨⟨a ≫ pullback.fst i (morphism x),?_⟩,Subtype.ext ((Category.assoc ..).trans he)⟩
    change (a ≫ pullback.fst i (morphism x)) ≫ i ≫ p = _
    rw [Category.assoc,← Category.assoc (pullback.fst _ _) i,← Category.assoc,he]
    exact x.property

def iso_homeo {q : Y ⟶ Spec CField} (i : Y ⟶ B) [IsIso i] (hi : i ≫ p = q) :
    Pt q ≃ₜ Pt p :=
  (open_embedding_over i hi).isEmbedding.toHomeomorphOfSurjective fun x =>
    show x ∈ Set.range (overMap i hi) by rw [analytic_range]; exact i.surjective (support x)

variable (L : OpenLine p f)

theorem product_eq : L.cart.isoPullback.hom ≫ productMap p Curve.lineMap = L.a ≫ p := by
  change L.cart.isoPullback.hom ≫ pullback.fst p (line ℂ) ≫ p = _
  rw [← Category.assoc,L.cart.isoPullback_hom_fst]

def coords : Pt (L.a ≫ p) ≃ₜ Pt p × ℂ :=
  (iso_homeo L.cart.isoPullback.hom (product_eq L)).trans
    ((productHomeo p Curve.lineMap).symm.trans ((Homeomorph.refl _).prodCongr Curve.linePoints.symm))

theorem coords_fst (x : Pt (L.a ≫ p)) :
    (coords L x).1 = overMap L.a rfl x := by
  apply Subtype.ext
  change (morphism x ≫ L.cart.isoPullback.hom) ≫ pullback.fst p (line ℂ) = morphism x ≫ L.a
  rw [Category.assoc,L.cart.isoPullback_hom_fst]

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
