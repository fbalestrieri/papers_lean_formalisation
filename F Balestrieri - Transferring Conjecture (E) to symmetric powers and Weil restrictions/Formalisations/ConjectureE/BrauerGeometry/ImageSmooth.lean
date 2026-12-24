import ConjectureE.BrauerGeometry.ImageChart
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Smooth descent along an arbitrary étale covering family -/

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

/-- Smoothness on a quasi-compact étale chart descends to its image,
since the factor through that open image is faithfully flat. -/
theorem smooth_on_image {a : W ⟶ X} {b : W ⟶ U} {f : X ⟶ Y} {i : U ⟶ Y}
    [Etale i] [QuasiCompact i] (sq : IsPullback a b f i) (hs : Smooth b) :
    ∃ V : Y.Opens, (V : Set Y) = Set.range i ∧ Smooth (f ∣_ V) := by
  let V : Y.Opens := ⟨Set.range i,i.isOpenMap.isOpen_range⟩
  have he : Set.range i ⊆ Set.range V.ι := by rw [V.range_ι]; exact Set.Subset.rfl
  let j := IsOpenImmersion.lift V.ι i he
  have hj : j ≫ V.ι = i := IsOpenImmersion.lift_fac ..
  haveI : Etale (j ≫ V.ι) := hj.symm ▸ ‹Etale i›
  haveI : QuasiCompact (j ≫ V.ι) := hj.symm ▸ ‹QuasiCompact i›
  haveI : Etale j := Etale.of_comp j V.ι
  haveI : QuasiCompact j := QuasiCompact.of_comp j V.ι
  haveI : Surjective j := by
    constructor
    intro x
    obtain ⟨u,hu⟩ := (show V.ι x ∈ Set.range i from x.property)
    refine ⟨u,V.ι.isOpenEmbedding.injective ?_⟩
    change (j ≫ V.ι) u = _
    rw [hj,hu]
  let t := isPullback_morphismRestrict f V
  have H : (b ≫ j) ≫ V.ι = a ≫ f := by rw [Category.assoc,hj,sq.w]
  let l := t.lift _ _ H
  have hl : IsPullback b l j (f ∣_ V) := by
    refine IsPullback.of_bot ?_ (t.lift_fst _ _ H).symm t
    rw [t.lift_snd _ _ H,hj]
    exact sq.flip
  let P : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hP : P j := ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
  exact ⟨V,rfl,MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := P) hl hP hs⟩

/-- Arbitrary étale charts are reduced to affine ones before descent. -/
theorem smooth_by_charts {f : X ⟶ Y} [QuasiSeparatedSpace Y]
    (h : ∀ y : Y, ∃ (U W : Scheme.{0}) (i : U ⟶ Y) (a : W ⟶ X) (b : W ⟶ U),
      Etale i ∧ y ∈ Set.range i ∧ IsPullback a b f i ∧ Smooth b) : Smooth f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Smooth)
  intro y
  obtain ⟨U,W,i,a,b,hi,⟨u,rfl⟩,sq,hs⟩ := h y
  obtain ⟨t,z,hz⟩ := U.affineCover.exists_eq u
  let j := U.affineCover.f t
  haveI : IsAffine (U.affineCover.X t) := inferInstance
  haveI : QuasiCompact (j ≫ i) := inferInstance
  have sq' := (IsPullback.of_hasPullback b j).paste_horiz sq
  obtain ⟨V,hV,hf⟩ := smooth_on_image sq' (inferInstanceAs (Smooth (pullback.snd b j)))
  refine ⟨V,?_,hf⟩
  change i u ∈ (V : Set Y)
  rw [hV]
  exact ⟨z,congrArg i hz⟩

end
end ConjectureE.BrauerGeometry.Image
