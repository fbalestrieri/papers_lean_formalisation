import ConjectureE.Disc.DiscBranch

/-! # The common special point and local length of coinciding branches -/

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

variable {F L C : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    [CommRing C] [Algebra F⟦X⟧ C] {X : Scheme.{0}} {p : X ⟶ Spec (.of F)}
    {u : Spec (.of L) ⟶ X} {g : Spec (.of C) ⟶ space p}

variable {A : Type} [CommRing A] [Algebra F A] [Algebra C A]
    (sq : IsPullback (base C A) (base F A) (base F⟦X⟧ C) (origin F))

namespace Branch
variable {a : Arc p u} (d : Branch g a)

def center : Spec (.of L) ⟶ Spec (.of A) :=
  sq.lift (origin L ≫ d.sectionMap) (base F L)
    (by rw [Category.assoc,d.over,origin_comp])

omit [Module.Finite F L] in
theorem center_fst : d.center sq ≫ base C A = origin L ≫ d.sectionMap := sq.lift_fst _ _ _

omit [Module.Finite F L] in
theorem center_snd : d.center sq ≫ base F A = base F L := sq.lift_snd _ _ _

omit [Module.Finite F L] in
theorem center_eval :
    d.center sq ≫ base C A ≫ g ≫ pullback.fst p (base F F⟦X⟧) = u := by
  rw [← Category.assoc,center_fst,Category.assoc,← Category.assoc d.sectionMap,
    show d.sectionMap ≫ g = _ from d.whole, a.section_fst,a.center]

omit [Module.Finite F L] in
theorem center_eq [Mono g] {b : Arc p u} (e : Branch g b) :
    d.center sq = e.center sq := by
  apply sq.hom_ext
  · apply (cancel_mono g).mp
    apply pullback.hom_ext
    · simp only [Category.assoc,center_eval]
    · rw [center_fst,center_fst,Category.assoc _ d.sectionMap,Category.assoc _ e.sectionMap,
        show d.sectionMap ≫ g = _ from d.whole,show e.sectionMap ≫ g = _ from e.whole,
        Category.assoc,Category.assoc,a.section_snd,b.section_snd]
  · rw [center_snd,center_snd]

omit [Module.Finite F L] in
theorem center_unit (c : C)
    (hc : algebraMap C A c ∉ (d.center sq (IsLocalRing.closedPoint L)).asIdeal) :
    IsUnit (d.φ c) := by
  have eq := congrArg Spec.preimage (d.center_fst sq)
  rw [Spec.preimage_comp,base,Spec.preimage_map,Spec.preimage_comp,sectionMap,origin,
    Spec.preimage_map,Spec.preimage_map] at eq
  have he : (Spec.preimage (d.center sq)).hom (algebraMap C A c) =
      PowerSeries.constantCoeff (d.φ c) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) c
  rw [PowerSeries.isUnit_iff_constantCoeff, ← he, ← IsLocalRing.notMem_maximalIdeal]
  have h : algebraMap C A c ∉ (Spec.map (Spec.preimage (d.center sq))
      (IsLocalRing.closedPoint L)).asIdeal := by rw [Spec.map_preimage]; exact hc
  exact h

end Branch
end
end ConjectureE.Disc
