import ConjectureE.Disc.ArcEmbedding
import ConjectureE.Disc.GenericDisc

/-! # Generic closed points of formal arcs -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) (u : Spec (.of L) ⟶ X)

/-- The arrow on spectra, also for coefficient maps between rings. -/
abbrev base (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))

theorem base_comp (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    base S T ≫ base R S = base R T := by
  rw [base,base,base,← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq]

abbrev η (F : Type) [Field F] := base F⟦X⟧ (Generic F)

theorem generic_cartesian :
    IsPullback (η L) (base (Generic F) (Generic L)) (base F⟦X⟧ L⟦X⟧) (η F) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_iff_isPushout.mpr (genericPushout F L))

structure Arc where
  map : Spec (.of L⟦X⟧) ⟶ X
  over : map ≫ p = base F L⟦X⟧
  center : origin L ≫ map = u

abbrev space := pullback p (base F F⟦X⟧)

def toDisc : extended (Generic F) p ⟶ space p :=
  pullback.lift (projection _ p) (structureMap _ p ≫ η F) (by
    rw [Category.assoc,base_comp]
    exact pullback.condition)

theorem toDisc_square : IsPullback (toDisc p) (structureMap _ p)
    (pullback.snd p (base F F⟦X⟧)) (η F) := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback p (base F F⟦X⟧))
  rw [pullback.lift_fst, base_comp]
  exact IsPullback.of_hasPullback p (toBase F (Generic F))

namespace Arc
variable {p u} (a : Arc p u)

def whole : Spec (.of L⟦X⟧) ⟶ space p :=
  pullback.lift a.map (base F⟦X⟧ L⟦X⟧) (by rw [a.over,base_comp])

def generic : Spec (.of (Generic L)) ⟶ extended (Generic F) p :=
  pullback.lift (η L ≫ a.map) (base (Generic F) (Generic L)) (by
    change _ = _ ≫ base F (Generic F)
    rw [Category.assoc,a.over,base_comp,base_comp])

omit [Module.Finite F L] in
theorem section_fst : a.whole ≫ pullback.fst p (base F F⟦X⟧) = a.map := pullback.lift_fst _ _ _

omit [Module.Finite F L] in
theorem section_snd : a.whole ≫ pullback.snd p (base F F⟦X⟧) = base F⟦X⟧ L⟦X⟧ :=
  pullback.lift_snd _ _ _

theorem generic_fst : a.generic ≫ projection _ p = η L ≫ a.map := pullback.lift_fst _ _ _

theorem generic_snd : a.generic ≫ structureMap _ p = base (Generic F) (Generic L) :=
  pullback.lift_snd _ _ _

theorem generic_square : IsPullback (η L) a.generic a.whole (toDisc p) := by
  apply IsPullback.of_bot _ _ (toDisc_square p)
  · rw [generic_snd,section_snd]
    exact generic_cartesian
  · apply pullback.hom_ext
    · rw [Category.assoc,section_fst,Category.assoc,toDisc,pullback.lift_fst]
      exact a.generic_fst.symm
    · rw [Category.assoc,section_snd,Category.assoc,toDisc,pullback.lift_snd,
        ← Category.assoc a.generic,generic_snd]
      exact generic_cartesian.w

variable [IsSeparated p] [IsClosedImmersion u]

instance closed : IsClosedImmersion a.whole := by
  haveI : IsClosedImmersion ((origin L ≫ a.whole) ≫ pullback.fst p (base F F⟦X⟧)) := by
    rw [Category.assoc,section_fst,a.center]
    infer_instance
  haveI := IsClosedImmersion.of_comp (origin L ≫ a.whole) (pullback.fst p (base F F⟦X⟧))
  exact closed_arc _ a.whole a.section_snd

instance closed_generic : IsClosedImmersion a.generic :=
  MorphismProperty.of_isPullback a.generic_square a.closed

open ConjectureEGeometry.ZeroCycles (imagePoint)
open ConjectureEGeometry.ZeroCycles.Localization (fieldPoint)

def genericPoint : ClosedPoint (extended (Generic F) p) :=
  imagePoint a.generic (fieldPoint (Generic L))

theorem generic_degree [LocallyOfFiniteType p] :
    degree (structureMap _ p) (point a.genericPoint) = (Module.finrank F L : ℤ) := by
  rw [← generic_rank F L]
  exact ConjectureEGeometry.ZeroCycles.Localization.degree_point_of_immersion
    (structureMap _ p) a.generic a.generic_snd

end Arc
end
end ConjectureE.Disc
