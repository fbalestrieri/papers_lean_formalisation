import ConjectureEGeometry.BrauerTransversalLift
import ConjectureEGeometry.BrauerAffineEpiCover
import ConjectureEGeometry.BrauerTransferBaseChange

/-! # Exact étale direct image along a finite locally free morphism

Every section lifts after passing to a free
chart, taking one affine surjective étale covering with a lift upstairs, and
taking the Weil restriction of this covering downstairs. Thus the direct image
preserves epimorphisms, and the étale adjunction gives exactness.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

theorem finiteFlat_map_epi {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    [Epi φ] : Epi ((etaleDirectImage f).map φ) := by
  apply (Sheaf.isLocallySurjective_iff_epi' (J := Y.smallEtaleTopology) AddCommGrpCat.{u}
    ((etaleDirectImage f).map φ)).mp
  constructor
  intro U z
  apply (etaleSieve_cover_iff _ _).mpr
  intro x
  obtain ⟨W, h, w, hW, hh, hw⟩ := freeChart_neighborhood f U x
  let j := pullback.fst W.hom f
  haveI : IsFinite j := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine W.left := hW.1
  haveI : IsAffine ((𝟭 Scheme).obj W.left) := hW.1
  haveI : IsAffine ((etaleBaseChange f).obj W).left := isAffine_of_isAffineHom j
  let zW := G.obj.map ((etaleBaseChange f).map h).op z
  obtain ⟨V, a, l, ha, he, hs, hl⟩ := sheafEpi_singleAffineCover φ zW
  obtain ⟨T, g, t, s, hg, ht, fac⟩ := freeChart_lift_cover f W hW V a w
  refine ⟨T, g ≫ h, t, ⟨F.obj.map s.op l, ?_⟩, inferInstanceAs (Etale (g.left ≫ h.left)),
    (congrArg (h.left ·) ht).trans hw⟩
  change φ.hom.app _ (F.obj.map s.op l) = G.obj.map ((etaleBaseChange f).map (g ≫ h)).op z
  rw [NatTrans.naturality_apply φ.hom, hl, ← ConcreteCategory.comp_apply,
    ← G.obj.map_comp, ← op_comp, fac, (etaleBaseChange f).map_comp, op_comp, G.obj.map_comp]
  rfl

/-- The finite locally free direct image on small étale sheaves of abelian
groups preserves finite colimits. As a right adjoint it also preserves limits. -/
theorem finiteFlatDirectImage_exact : PreservesFiniteColimits (etaleDirectImage f) :=
  directImage_exact_of_preservesEpis f (fun φ _ => finiteFlat_map_epi f φ)

local instance (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] :
    PreservesFiniteColimits (etaleDirectImage p) := finiteFlatDirectImage_exact p

/-- Canonical transfer on étale cohomology with coefficients in the sheaf of units. -/
abbrev finiteFlatCohomologicalTrace (n : ℕ) := cohomologicalTransfer f (finiteFlatNorm f) n

/-- Canonical transfer of cohomological Brauer classes for a finite locally free cover. -/
abbrev finiteFlatBrauerTrace := finiteFlatTransfer f

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'}
  [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] {h : X' ⟶ X} {g : Y' ⟶ Y}

/-- Cartesian base change of the Brauer trace, including ramified fibres. -/
theorem finiteFlatBrauerTrace_baseChange (cart : IsPullback h f' f g) (b : Brauer X) :
    brauerPullback g (finiteFlatBrauerTrace f b) = finiteFlatBrauerTrace f' (brauerPullback h b) :=
  finiteFlatBrauerTransfer_baseChange cart b

end
end ConjectureEGeometry.EtaleBrauer
