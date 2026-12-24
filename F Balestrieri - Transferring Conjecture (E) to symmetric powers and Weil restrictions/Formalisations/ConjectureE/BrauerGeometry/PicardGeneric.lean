import ConjectureE.BrauerGeometry.PicardBoundary
import ConjectureE.BrauerGeometry.PicardExtension
import ConjectureE.DivisionTheory.DivisionCardinality
import ConjectureE.DivisionTheory.DivisionNormalized
import ConjectureE.GeometricCohomology.GraphModification
import ConjectureE.DivisionTheory.DivisionFamilyLine

/-! # Detection on one complex member of a pointed smooth family -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
open DivisionTheory.Division Hypersurface Cardinal
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

variable [CharZero k] [IsIntegral S] {f : Y ⟶ S} [Smooth f] [IsProper f] [GeometricallyIntegral f]
    {s : S ⟶ Y} {β : Y ⟶ X} {x₀ : space k ⟶ X}

theorem generic_zero (d : S ⟶ space k) [Smooth d] (hs : s ≫ f = 𝟙 _)
    (hβ : s ≫ β = d ≫ x₀) (e : S.functionField →+* ℂ)
    {w : T ⟶ Y} {q : T ⟶ space ℂ}
    (sq : IsPullback w q f (spec e ≫ genericMorphism S)) (x : Pic.H X)
    (he : cohomologicalPullback (w ≫ β) 1 x = 0) : cohomologicalPullback β 1 x = 0 := by
  haveI := integral_source f
  haveI : Surjective f := ⟨fun y => ⟨s y,congrArg (fun u : S ⟶ S => u y) hs⟩⟩
  haveI : ∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t) :=
    Projection.factorial_stalk (f ≫ d)
  haveI : ∀ t : S, UniqueFactorizationMonoid (S.presheaf.stalk t) :=
    Projection.factorial_stalk d
  let η := genericMorphism S
  let a := (Spec.preimage (η ≫ d)).hom
  letI : Algebra k S.functionField := a.toAlgebra
  haveI : CharZero S.functionField :=
    charZero_of_injective_algebraMap (algebraMap k S.functionField).injective
  let v := pullback.fst f η
  let u := pullback.snd f η
  let b := pullback.lift (η ≫ s) (𝟙 _) (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have hb : b ≫ u = 𝟙 _ := pullback.lift_snd ..
  have h : cohomologicalPullback s 1 (cohomologicalPullback β 1 x) = 0 := by
    haveI := line_field k
    rw [← cohomologicalPullback_comp,hβ,cohomologicalPullback_comp,
      Subsingleton.elim (cohomologicalPullback x₀ 1 x) 0,map_zero]
  apply normalized_zero (IsPullback.of_hasPullback f η) hs _ h
  let l := pullback.lift w (q ≫ spec e) (sq.w.trans (Category.assoc ..).symm)
  have hl : IsPullback l q u (spec e) := by
    apply IsPullback.of_right _ (show l ≫ u = q ≫ spec e from pullback.lift_snd ..)
      (IsPullback.of_hasPullback f η)
    rw [show l ≫ pullback.fst f η = w from pullback.lift_fst ..]
    exact sq
  apply extension_zero ⟨b,hb⟩ hl
  rw [← cohomologicalPullback_comp,show l ≫ pullback.fst f η = w from pullback.lift_fst ..,
    ← cohomologicalPullback_comp]
  exact he

/-- Suppose the total space maps to X, covers a nonempty open there
birationally, and has a section collapsed to one point. If the Picard group of
its complex geometric generic member is finitely generated then so is Pic X. -/
theorem finite_family (p : X ⟶ space k) (hp : Variety p)
    (d : S ⟶ space k) [Smooth d] (hs : s ≫ f = 𝟙 _)
    (hβ : s ≫ β = d ≫ x₀) [Nonempty V] (j : V ⟶ Y)
    [IsOpenImmersion (j ≫ β)] (hk : #k ≤ 𝔠)
    (h : ∀ (t : space ℂ ⟶ S) {Z : Scheme.{0}} {u : Z ⟶ Y} {q : Z ⟶ space ℂ},
      IsPullback u q f t → Module.Finite ℤ (Pic.H Z)) :
    Module.Finite ℤ (Pic.H X) := by
  let a := (Spec.preimage (genericMorphism S ≫ d)).hom
  letI : Algebra k S.functionField := a.toAlgebra
  haveI : CharZero S.functionField :=
    charZero_of_injective_algebraMap (algebraMap k S.functionField).injective
  obtain ⟨e⟩ := DivisionTheory.Division.embed_complex (card_function d hk)
  let t := spec e ≫ genericMorphism S
  let w := pullback.fst f t
  haveI := h t (IsPullback.of_hasPullback f t)
  haveI := hp.integral _
  haveI := hp.smooth
  haveI := hp.proper
  haveI := GeometricCohomology.ProjectiveGraph.finite_type_noetherian p
  haveI : ∀ y : X, UniqueFactorizationMonoid (X.presheaf.stalk y) :=
    Projection.factorial_stalk p
  haveI := supported_finite (j ≫ β)
  apply finite_by_test (cohomologicalPullback (w ≫ β) 1) (cohomologicalPullback (j ≫ β) 1)
  intro x hx
  rw [cohomologicalPullback_comp,
    generic_zero d hs hβ e (IsPullback.of_hasPullback f t) x hx,map_zero]

end
end ConjectureE.BrauerGeometry.Picard
