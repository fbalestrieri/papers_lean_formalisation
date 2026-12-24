import Transfer.BirationalResolve

/-! # Graphs of rational maps with universally invertible Chow projection -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open TopologicalSpace CurveMap ChowFiniteOrder ProjectiveSpace

variable {U V : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

/-- A resolution of the graph of a rational map whose first projection
induces a universal isomorphism on Chow groups of zero-cycles. -/
structure Graph (p : X ⟶ space k) (q : Y ⟶ space k) where
  V : Scheme.{0}
  fst : V ⟶ X
  snd : V ⟶ Y
  comm : snd ≫ q = fst ≫ p
  variety : Variety (fst ≫ p)
  universal : Universal fst

/-- Evaluation on the entire domain, including after any base change. -/
def Graph.Extends (G : Graph p q) (j : U ⟶ X) (t : U ⟶ Y) : Prop :=
  ∀ {W : Scheme.{0}} (a : W ⟶ G.V) (u : W ⟶ U), a ≫ G.fst = u ≫ j → a ≫ G.snd = u ≫ t

theorem generic_lift [AlgebraicGeometry.IsIntegral X] (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] :
    ∃ a : Spec X.functionField ⟶ U, a ≫ j = genericMorphism X := by
  obtain ⟨x⟩ := ‹Nonempty U›
  have hr : Set.range (genericMorphism X) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    haveI : Subsingleton (Spec X.functionField) := inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
    rw [Subsingleton.elim z (IsLocalRing.closedPoint X.functionField),
      genericMorphism,Scheme.fromSpecStalk_closedPoint]
    exact ((genericPoint_spec X).specializes (Set.mem_univ (j x))).mem_open
      j.isOpenEmbedding.isOpen_range (Set.mem_range_self x)
  exact ⟨_,IsOpenImmersion.lift_fac j _ hr⟩

theorem Graph.extends_of_generic (G : Graph p q) [IsSeparated q]
    (j : U ⟶ X) [IsOpenImmersion j] (t : U ⟶ Y) (ht : t ≫ q = j ≫ p)
    [AlgebraicGeometry.IsIntegral G.V] (a : Spec G.V.functionField ⟶ U)
    (ha : genericMorphism G.V ≫ G.fst = a ≫ j)
    (he : genericMorphism G.V ≫ G.snd = a ≫ t) :
    G.Extends j t := by
  let d := pullback.fst G.fst j
  let e := pullback.snd G.fst j
  let i := pullback.lift _ _ ha
  have hi : i ≫ d = genericMorphism G.V := pullback.lift_fst ..
  have hi' : i ≫ e = a := pullback.lift_snd ..
  haveI : IsDominant (i ≫ d) := by rw [hi]; exact generic_dominant _
  haveI := IsDominant.of_comp_of_isOpenImmersion i d
  haveI := isReduced_of_isOpenImmersion d
  have h : d ≫ G.snd = e ≫ t := by
    apply ext_of_isDominant_of_isSeparated q _ i
    · rw [← Category.assoc,hi,he,← Category.assoc,hi']
    rw [Category.assoc,G.comm,Category.assoc,ht,← Category.assoc,
      show d ≫ G.fst = e ≫ j from pullback.condition,Category.assoc]
  intro W b u hu
  have hb := congrArg (pullback.lift _ _ hu ≫ ·) h
  change _ ≫ _ ≫ _ = _ ≫ _ ≫ _ at hb
  rwa [← Category.assoc,pullback.lift_fst,← Category.assoc,pullback.lift_snd] at hb

/-- A morphism on a nonempty open of a smooth projective variety has
a resolved graph. Over the domain the entire resolved graph still gives
the prescribed morphism. -/
theorem graph [CharZero k] (hp : Variety p) (hq : ProjectiveOver q)
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] (t : U ⟶ Y)
    (ht : t ≫ q = j ≫ p) : ∃ G : Graph p q, G.Extends j t := by
  haveI := hp.integral
  haveI := hq.proper q
  obtain ⟨u,hu⟩ := generic_lift j
  obtain ⟨V,f,g,hv,hf,hg,h⟩ := resolve p hp q hq (u ≫ t)
    (by rw [Category.assoc,ht,← Category.assoc,hu])
  haveI := hv.integral
  haveI := hf.dominant
  let G : Graph p q := ⟨V,f,g,hg,hv,hf⟩
  refine ⟨G,G.extends_of_generic j t ht (genericMap f ≫ u) ?_ ?_⟩
  · rw [Category.assoc,hu]
    exact (pull_spec f).symm
  rw [Category.assoc]
  exact h

end
end ConjectureE.Transfer.Birational
