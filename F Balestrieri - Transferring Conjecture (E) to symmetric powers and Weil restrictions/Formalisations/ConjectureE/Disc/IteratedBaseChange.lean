import ConjectureE.Disc.ArcAvoidance

/-! # Passing from iterated to direct scalar extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
open ConjectureEGeometry.ZeroCycles (imagePoint)
open ConjectureEGeometry.ZeroCycles.Localization (fieldPoint)
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {k : Type} [Field k] (F K : Type) [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of k))

theorem direct_square :
    IsPullback (projection K (structureMap F p) ≫ projection F p)
      (structureMap K (structureMap F p)) p (toBase k K) := by
  have h := (IsPullback.of_hasPullback (structureMap F p) (toBase F K)).paste_horiz
    (IsPullback.of_hasPullback p (toBase k F))
  rw [show toBase F K ≫ toBase k F = toBase k K from base_comp k F K] at h
  exact h

def direct : extended K (structureMap F p) ≅ extended K p :=
  (direct_square F K p).isoPullback

theorem direct_fst : (direct F K p).hom ≫ projection K p =
    projection K (structureMap F p) ≫ projection F p :=
  (direct_square F K p).isoPullback_hom_fst

theorem direct_snd : (direct F K p).hom ≫ structureMap K p =
    structureMap K (structureMap F p) := (direct_square F K p).isoPullback_hom_snd

def directPoint (x : ClosedPoint (extended K (structureMap F p))) : ClosedPoint (extended K p) :=
  imagePoint (direct F K p).hom x

theorem directPoint_injective : Function.Injective (directPoint F K p) :=
  fun _ _ h => Subtype.ext ((direct F K p).hom.injective (congrArg Subtype.val h))

theorem directPoint_degree [LocallyOfFiniteType p] (x : ClosedPoint (extended K (structureMap F p))) :
    degree (structureMap K p) (point (directPoint F K p x)) =
      degree (structureMap K (structureMap F p)) (point x) := by
  let f := (direct F K p).hom
  have he := DFunLike.congr_fun
    (ConjectureEGeometry.ZeroCycles.degree_pushforward f (structureMap K p)) (point x)
  change ConjectureEGeometry.ZeroCycles.degree _ (ConjectureEGeometry.ZeroCycles.pushforward f
    (ConjectureEGeometry.ZeroCycles.point x)) = _ at he
  rw [ConjectureEGeometry.ZeroCycles.pushforward_point,
    ConjectureEGeometry.ZeroCycles.Localization.multiplicity_closedImmersion,
    one_smul] at he
  change degree (structureMap K p) (point (directPoint F K p x)) =
    degree (f ≫ structureMap K p) (point x) at he
  rw [show f ≫ structureMap K p = _ from direct_snd F K p] at he
  exact he

open scoped Classical in
def directSupport (Z : Finset (ClosedPoint (extended K (structureMap F p)))) :
    Finset (ClosedPoint (extended K p)) :=
  Z.image (directPoint F K p)

theorem directSupport_degree [LocallyOfFiniteType p]
    (Z : Finset (ClosedPoint (extended K (structureMap F p)))) :
    degree (structureMap K p) (reduced (directSupport F K p Z)) =
      degree (structureMap K (structureMap F p)) (reduced Z) := by
  classical
  rw [directSupport,reduced,Finset.sum_image (directPoint_injective F K p).injOn,
    map_sum,reduced,map_sum]
  exact Finset.sum_congr rfl fun x _ => directPoint_degree F K p x

end
end ConjectureE.Disc
