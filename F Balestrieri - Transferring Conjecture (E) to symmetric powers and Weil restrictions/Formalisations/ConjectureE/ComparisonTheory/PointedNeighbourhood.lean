import ConjectureE.ComparisonTheory.ExtendCover
import ConjectureE.ComparisonTheory.OpenLineSection

/-! # A pointed étale neighbourhood of the complex base -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

open Spread
variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}
open GeometricCohomology.Jet GeometricCohomology.Jet.Analytification ConjectureEGeometry.ComplexPoints

theorem unique_rational [IsAffine X] (q q' : X ⟶ space ℚ) : q = q' := by
  apply (cancel_epi X.isoSpec.inv).mp
  have he : Spec.preimage (X.isoSpec.inv ≫ q) = Spec.preimage (X.isoSpec.inv ≫ q') :=
    CommRingCat.hom_ext (RingHom.ext_rat _ _)
  exact (Spec.map_preimage _).symm.trans ((congrArg Spec.map he).trans (Spec.map_preimage _))

variable {d : Y ⟶ T} {i : B ⟶ T} {p : B ⟶ space ℂ} {y : space ℂ ⟶ B}
    {u : W ⟶ Y} {b : W ⟶ space ℂ}

theorem Extension.neighbourhood [IsAffine B] [Smooth p]
    (L : Extension d (y ≫ i) u b) (hy : y ≫ p = 𝟙 _) :
    ∃ (E : Scheme.{0}) (_ : IsAffine E) (_ : IsIntegral E) (h : E ⟶ B) (_ : Etale h)
      (z : E ⟶ L.V) (c : space ℂ ⟶ E),
        c ≫ h = y ∧ c ≫ z ≫ L.g = L.c ∧ (z ≫ L.g) ≫ L.i ≫ L.G.down = h ≫ i := by
  haveI := line_smooth L.chart
  haveI : Smooth L.b := MorphismProperty.of_isPullback L.cart inferInstance
  obtain ⟨x,hx,-⟩ := point_in L.b isOpen_univ.isLocallyClosed Set.univ_nonempty
  have hx' : x ≫ L.b = 𝟙 _ := hx.trans (Spec.map_id _)
  let t := L.g ≫ L.i ≫ L.G.down
  have ht : (x ≫ L.a) ≫ L.g = L.c := by
    rw [Category.assoc,L.cart.w,← Category.assoc,hx',Category.id_comp]
  have he : (x ≫ L.a) ≫ t = y ≫ i := by
    rw [← Category.assoc (x ≫ L.a) L.g,ht,← Category.assoc,L.hc,L.G.eq]
  let w := pullback.lift (x ≫ L.a) y he
  let j := pullback.fst t i
  let r := pullback.snd t i
  have hw : w ≫ r = y := pullback.lift_snd ..
  have hw' : w ≫ j = x ≫ L.a := pullback.lift_fst ..
  haveI : Smooth t := L.smooth
  obtain ⟨E,hE,hE',l,hl,c,hc⟩ :=
    SectionLift.through p r w (by rw [← Category.assoc,hw,hy])
  refine ⟨E,hE,hE',l ≫ r,hl,l ≫ j,c,?_,?_,?_⟩
  · rw [← Category.assoc,hc,hw]
  · rw [Category.assoc,← Category.assoc c,hc,← Category.assoc,hw',ht]
  · rw [Category.assoc,Category.assoc,Category.assoc]
    exact congrArg (fun m => l ≫ m) (show j ≫ t = r ≫ i from pullback.condition)

end
end ConjectureE.ComparisonTheory.Curves
