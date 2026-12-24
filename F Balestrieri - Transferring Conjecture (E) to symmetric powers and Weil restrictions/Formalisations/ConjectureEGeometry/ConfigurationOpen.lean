import ConjectureEGeometry.DiscriminantOpen

/-! # The finite étale marked configuration correspondence

On an affine chart, the union of the discriminant opens parametrizes
configurations separated by at least one coordinate. The marked projection
is finite étale over this entire open.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u v

theorem restrict_union {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {J : Type v} (U : J → Y.Opens) (h : ∀ j, P (f ∣_ U j)) :
    P (f ∣_ ⨆ j, U j) := by
  let W := iSup U
  let V (j : J) : W.toScheme.Opens := W.ι ⁻¹ᵁ U j
  have cover : iSup V = ⊤ := by
    apply W.ι.image_injective
    change (W.ι ''ᵁ iSup V) = (W.ι ''ᵁ ⊤)
    rw [Scheme.Hom.image_iSup, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
    change (⨆ j, W.ι ''ᵁ W.ι ⁻¹ᵁ U j) = W
    simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact iSup_congr (fun j ↦ inf_eq_right.mpr (le_iSup U j))
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := P) V cover
  intro j
  rw [P.arrow_mk_iso_iff (morphismRestrictRestrict f W (V j))]
  have eq : W.ι ''ᵁ V j = U j := by
    change W.ι ''ᵁ (W.ι ⁻¹ᵁ U j) = U j
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_iSup U j)]
  exact eq ▸ h j

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]
variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Configurations distinguished by some function on the affine chart. -/
def configurationOpen : (Spec (.of (invariantRing k A ι))).Opens :=
  ⨆ a : A, PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) a)

/-- The marked incidence morphism over the configuration open. -/
abbrev configurationProjection (i : ι) :=
  markedProjection k A ι i ∣_ configurationOpen k A ι

private theorem basicOpen_property (i : ι) (a : A) (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] (h : P (discriminantProjection (k := k) i a)) :
    P (markedProjection k A ι i ∣_ PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) a)) := by
  let g := Spec.map (CommRingCat.ofHom
    (algebraMap (invariantRing k A ι) (discriminantOpen (k := k) (ι := ι) a)))
  let f := markedProjection k A ι i
  have hr : g.opensRange = PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) a) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  rw [← hr, P.arrow_mk_iso_iff (morphismRestrictOpensRange f g)]
  let e := (discriminantPullbackIso (k := k) i a).symm ≪≫ pullbackSymmetry g f
  have he : e.hom ≫ pullback.snd f g = discriminantProjection (k := k) i a := by
    dsimp [e]
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact discriminantPullbackIso_projection i a
  exact (P.cancel_left_of_respectsIso e.hom _).mp (he ▸ h)

/-- Forgetting the mark is finite étale on the union of the discriminant opens. -/
theorem configurationProjection_finite_etale (i : ι) :
    IsFinite (configurationProjection k A ι i) ∧ Etale (configurationProjection k A ι i) := by
  constructor
  · apply restrict_union _ (@IsFinite)
    exact fun a ↦ basicOpen_property k A ι i a _ (discriminantProjection_finite_etale i a).1
  · apply restrict_union _ (@Etale)
    exact fun a ↦ basicOpen_property k A ι i a _ (discriminantProjection_finite_etale i a).2

end
end ConjectureEGeometry.AffineSymmetricPower
