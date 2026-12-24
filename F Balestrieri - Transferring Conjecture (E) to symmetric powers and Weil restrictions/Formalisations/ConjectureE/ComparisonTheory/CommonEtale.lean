import ConjectureE.ComparisonTheory.GenericSection

/-! # A generic smooth parameter and a common étale neighbourhood -/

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

variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}
open CurveMap SpreadCover

theorem generic_smooth [IsIntegral S] [IsIntegral T] (f : S ⟶ T) [LocallyOfFiniteType f]
    [IsDominant f] (p : T ⟶ space ℚ) [LocallyOfFiniteType p] :
    letI := LocallyOfFiniteType.isLocallyNoetherian p
    genericPoint S ∈ f.smoothLocus := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  let U := (f ≫ p).smoothLocus
  let x : U := ⟨_,(f ≫ p).genericPoint_mem_smoothLocus_of_perfectField⟩
  haveI : Smooth ((U.ι ≫ f) ≫ p) := by
    rw [Category.assoc,← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun t _ => t.property
  have hx := GenericSmoothness.smooth_along_generic (U.ι ≫ f) p x (generic_image f)
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at hx
  exact hx

theorem smooth_over_locus (m : X ⟶ S) [Smooth m] (f : S ⟶ T)
    [LocallyOfFinitePresentation f] (hm : Set.range m ⊆ f.smoothLocus) :
    Smooth (m ≫ f) := by
  let u := f.smoothLocus.ι
  haveI : Smooth (u ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun t _ => t.property
  let w := IsOpenImmersion.lift u m (show Set.range m ⊆ Set.range u by
    rw [Scheme.Opens.range_ι];exact hm)
  have he : w ≫ u = m := IsOpenImmersion.lift_fac ..
  have H : IsPullback (𝟙 X) w m u := .of_horiz_isIso_mono ⟨by rw [Category.id_comp,he]⟩
  haveI : Smooth w := MorphismProperty.of_isPullback H inferInstance
  rw [← he,Category.assoc]
  infer_instance

theorem common_etale [IsIntegral S] [IsIntegral T] (f : S ⟶ T) [LocallyOfFiniteType f]
    [IsDominant f] (p : T ⟶ space ℚ) [LocallyOfFiniteType p]
    (a : D ⟶ S) [Smooth a] (r : Y ⟶ D) (w : V ⟶ Y)
    (x : V) (hx : x ∈ locus w) (ht : x ∈ locus (w ≫ r))
    (he : (w ≫ r ≫ a) x = genericPoint S) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (_ : Nonempty U) (l : U ⟶ V),
      IsOpenImmersion l ∧ Etale (l ≫ w) ∧ Etale (l ≫ w ≫ r) ∧ Smooth ((l ≫ w ≫ r) ≫ a ≫ f) := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  let O := (w ≫ r ≫ a) ⁻¹ᵁ f.smoothLocus
  have ho : x ∈ O := show (w ≫ r ≫ a) x ∈ f.smoothLocus from he.symm ▸ generic_smooth f p
  obtain ⟨_,⟨U,hU,rfl⟩,hu,h⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ locus w ∩ locus (w ≫ r) ∩ (O : Set V) from ⟨⟨hx,ht⟩,ho⟩)
    (((locus_open w).inter (locus_open _)).inter O.isOpen)
  change V.Opens at U
  have h' : Set.range U.ι ⊆ locus w ∩ locus (w ≫ r) ∩ (O : Set V) := by
    rw [Scheme.Opens.range_ι];exact h
  haveI := etale_on (w ≫ r) U.ι (fun _ hz => (h' hz).1.2)
  refine ⟨U,hU,⟨_,hu⟩,U.ι,inferInstance,etale_on w _ (fun _ hz => (h' hz).1.1),
    inferInstance,?_⟩
  rw [← Category.assoc]
  apply smooth_over_locus
  rintro _ ⟨z,rfl⟩
  exact (h' ⟨z,rfl⟩).2

end
end ConjectureE.ComparisonTheory.Curves
