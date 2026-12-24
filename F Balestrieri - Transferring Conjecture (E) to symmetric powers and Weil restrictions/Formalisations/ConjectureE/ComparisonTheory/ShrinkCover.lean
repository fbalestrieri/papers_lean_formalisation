import ConjectureE.ComparisonTheory.GeometricEtale
import ConjectureE.GeometricCohomology.Jets.Dominant
import ConjectureE.ComparisonTheory.PointedStage

/-! # An affine neighbourhood retaining a surjective étale cover -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {A B D R E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing R] [CommRing E]

open SpreadCover CurveMap Topology TopologicalSpace

theorem shrink [IsIntegral S] (η : space Ω ⟶ S) [IsDominant η]
    {B : Set S} (hc : IsConstructible B) (h : genericPoint S ∉ B) :
    ∃ F : Stage η, IsOpenImmersion F.down ∧ Set.range F.down ⊆ Bᶜ := by
  have hn := (GeometricCohomology.Jet.generic_neighborhood (η := genericPoint S)
    (fun x => (genericPoint_spec S).specializes trivial) B hc).2 h
  obtain ⟨O,ho,hO,hx⟩ := mem_nhds_iff.mp hn
  obtain ⟨_,⟨U,hU,rfl⟩,ht,hsub⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hx hO
  change S.Opens at U
  haveI : Nonempty U := ⟨_,ht⟩
  have he : Set.range η ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (space Ω)),generic_image η]
    exact ht
  let v := IsOpenImmersion.lift U.ι η he
  have e : v ≫ U.ι = η := IsOpenImmersion.lift_fac ..
  haveI : IsDominant (v ≫ U.ι) := by rw [e]; infer_instance
  let F : Stage η := {
    base := U
    down := U.ι
    pt := v
    eq := e
    aff := hU
    dense := IsDominant.of_comp_of_isOpenImmersion v U.ι }
  exact ⟨F,inferInstanceAs (IsOpenImmersion U.ι),show Set.range U.ι ⊆ Bᶜ by
    rw [Scheme.Opens.range_ι]; exact hsub.trans ho⟩

theorem bad_set [IsAffine X] [IsAffine Y] [IsAffine S] [IsLocallyNoetherian S]
    (f : X ⟶ Y) (p : Y ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType p] :
    IsConstructible ((f ≫ p) '' (locus f)ᶜ ∪ p '' (Set.range f)ᶜ) := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : AlgebraicGeometry.IsNoetherian X :=
    (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨inferInstance,inferInstance⟩
  have ha := (NoetherianSpace.isCompact (locus f)).isConstructible (locus_open f)
  have hr : IsConstructible (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isConstructible_image (isCompact_univ.isConstructible isOpen_univ)
  exact ((f ≫ p).isConstructible_image ha.compl).union (p.isConstructible_image hr.compl)

/-- Both defects are constructible. Their images avoid the generic
point, so a single open neighbourhood removes them simultaneously. -/
theorem shrink_cover [IsAffine X] [IsAffine Y] [IsAffine S] [IsIntegral S]
    [IsLocallyNoetherian S] {f : X ⟶ Y} {p : Y ⟶ S} {η : space Ω ⟶ S} [IsDominant η]
    {i : T ⟶ X} {g : T ⟶ V} {j : V ⟶ Y} {q : V ⟶ space Ω}
    [LocallyOfFiniteType f] [LocallyOfFiniteType p] [Etale g] [Surjective g]
    (sq : IsPullback i g f j) (base : IsPullback j q p η) :
    ∃ F : Stage η, IsOpenImmersion F.down ∧
      Etale (pullback.snd f (pullback.fst p F.down)) ∧
      Surjective (pullback.snd f (pullback.fst p F.down)) := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  have hz : genericPoint S ∉ ((f ≫ p) '' (locus f)ᶜ ∪ p '' (Set.range f)ᶜ) := by
    rintro (⟨x,hx,he⟩|⟨y,hy,he⟩)
    · obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback (sq.paste_vert base)
        x (genericPoint (space Ω)) (he.trans (generic_image η).symm)
      exact hx (geometric_etale sq base ⟨z,hz⟩)
    · obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback base
        y (genericPoint (space Ω)) (he.trans (generic_image η).symm)
      obtain ⟨t,rfl⟩ := g.surjective z
      exact hy ⟨i t,by rw [← Scheme.Hom.comp_apply,sq.w]; exact hz⟩
  obtain ⟨F,u,hF⟩ := shrink η (bad_set f p) hz
  let a := pullback.fst p F.down
  let b := pullback.snd p F.down
  let w := pullback.fst f a
  let m := pullback.snd f a
  have ea : a ≫ p = b ≫ F.down := pullback.condition
  have ew : w ≫ f = m ≫ a := pullback.condition
  refine ⟨F,u,?_,?_⟩
  · haveI : Etale (w ≫ f) := by
      apply etale_on
      rintro _ ⟨z,rfl⟩
      by_contra ht
      apply hF ⟨b (m z),rfl⟩
      left
      exact ⟨w z,ht,by rw [← Scheme.Hom.comp_apply,← Category.assoc,ew,Category.assoc,ea]; rfl⟩
    haveI : Etale (m ≫ a) := by rw [← ew]; infer_instance
    exact Etale.of_comp m a
  · constructor
    intro z
    have ht : a z ∈ Set.range f := by
      by_contra hy
      exact hF ⟨b z,rfl⟩ (Or.inr ⟨a z,hy,by rw [← Scheme.Hom.comp_apply,ea]; rfl⟩)
    obtain ⟨x,hx⟩ := ht
    obtain ⟨t,-,ht⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f a) x z hx
    exact ⟨t,ht⟩

end
end ConjectureE.SheafLift.Spread
