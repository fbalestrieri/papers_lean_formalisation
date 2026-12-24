import ConjectureE.BrauerGeometry.ImageChart
import ConjectureE.GeometricCohomology.SingularStratification
import ConjectureE.PowerFree.ReducedPullback

/-! # Reduced closed images and étale restrictions -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.BrauerGeometry.Image
open ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K : Type} [Field k] [Field K]
    {U V W X Y Z : Scheme.{0}} {p : Y ⟶ Spec (.of k)}
    {q : U ⟶ Spec (.of k)} {r : V ⟶ Spec (.of k)} {m d n : ℕ}

/-- Two reduced closed subschemes with the same support are isomorphic
over their common ambient scheme. -/
theorem reduced_iso {a : X ⟶ Z} {b : Y ⟶ Z} [IsClosedImmersion a] [IsClosedImmersion b]
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced Y]
    (he : Set.range a = Set.range b) : ∃ t : X ⟶ Y, IsIso t ∧ t ≫ b = a := by
  let l := pullback.fst a b
  let r := pullback.snd a b
  have sq := IsPullback.of_hasPullback a b
  haveI : Surjective l := by
    constructor
    intro x
    obtain ⟨y,hy⟩ := (show a x ∈ Set.range b by rw [← he]; exact ⟨x,rfl⟩)
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
    exact ⟨z,hz⟩
  haveI : Surjective r := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := (show b y ∈ Set.range a by rw [he]; exact ⟨y,rfl⟩)
    obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback sq x y hx
    exact ⟨z,hz⟩
  haveI := isIso_of_isClosedImmersion_of_surjective l
  haveI := isIso_of_isClosedImmersion_of_surjective r
  refine ⟨inv l ≫ r,inferInstance,?_⟩
  rw [Category.assoc,← cancel_epi l,IsIso.hom_inv_id_assoc]
  exact sq.w.symm

theorem reduced_pullback {a : X ⟶ Z} {b : Y ⟶ U} {j : U ⟶ Z}
    [IsClosedImmersion a] [IsClosedImmersion b] [Etale j]
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian X]
    (he : j ⁻¹' Set.range a = Set.range b) : ∃ t : Y ⟶ X, IsPullback t b a j := by
  have sq := IsPullback.of_hasPullback a j
  haveI := PowerFree.geometric_reduced (pullback.fst a j)
  haveI := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (pullback.fst a j)
  have h : Set.range b = Set.range (pullback.snd a j) := by
    rw [← he]
    refine Set.Subset.antisymm ?_ ?_
    · rintro u ⟨x,hx⟩
      obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback sq x u hx
      exact ⟨z,hz⟩
    rintro _ ⟨z,rfl⟩
    exact ⟨_,congrArg (fun f => f z) sq.w⟩
  obtain ⟨u,_,hu⟩ := reduced_iso h
  have sq' : IsPullback u b (pullback.snd a j) (𝟙 U) :=
    .of_horiz_isIso ⟨by rw [hu,Category.comp_id]⟩
  have H := sq'.paste_horiz sq
  rw [Category.id_comp] at H
  exact ⟨_,H⟩

namespace Chart

/-- This particular chart realizes the indicated global closed subscheme,
including the embedding into relative projective space. -/
def Realizes (C : Chart p m d) (j : X ⟶ overP p d) : Prop :=
  ∃ v : overP C.q m ⟶ X,
    IsPullback v (first C.q m) (j ≫ first p d) C.i ∧ v ≫ j = C.map

theorem realizes_of_preimage (hp : Variety p) (j : X ⟶ overP p d) [IsClosedImmersion j]
    [AlgebraicGeometry.IsReduced X] (C : Chart p m d)
    (he : C.ambient ⁻¹' Set.range j = Set.range C.embedding) : C.Realizes j := by
  haveI := hp.smooth
  haveI := first_smooth p d
  haveI := first_smooth C.q m
  haveI : Smooth C.q := by rw [← C.over]; infer_instance
  haveI := LocallyOfFiniteType.isLocallyNoetherian (j ≫ first p d ≫ p)
  haveI := PowerFree.geometric_reduced (first C.q m ≫ C.q)
  haveI := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (first C.q m ≫ C.q)
  obtain ⟨v,hv⟩ := reduced_pullback he
  refine ⟨v,?_,hv.w⟩
  have H := hv.paste_vert (change_square C.i C.over d)
  rwa [C.embedding_first] at H

variable {ι : Sort*} (F : ι → Chart p m d)

theorem glue (hp : Variety p) (hc : Cover F) (h : ∀ s t, (F s).Agrees (F t)) :
    ∃ (X : Scheme.{0}) (j : X ⟶ overP p d), IsClosedImmersion j ∧
      Set.range j = support F ∧ ∀ t, (F t).Realizes j := by
  have hd := closed_support F hc h
  let I := GeometricCohomology.Jet.reducedIdeal hd
  haveI := GeometricCohomology.Jet.Stratification.reduced_subscheme hd
  have he : Set.range I.subschemeι = support F :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  refine ⟨I.subscheme,I.subschemeι,inferInstance,he,fun t => ?_⟩
  apply realizes_of_preimage hp _ _
  rw [he,preimage_support F h]

end Chart

end
end ConjectureE.BrauerGeometry.Image
