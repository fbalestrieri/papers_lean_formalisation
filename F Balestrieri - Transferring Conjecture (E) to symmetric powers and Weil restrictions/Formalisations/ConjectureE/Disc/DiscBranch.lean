import ConjectureE.Disc.SeparateArcs

/-! # Branches on a finite subscheme of a formal family -/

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

omit [Module.Finite F L] in
theorem origin_comp : origin L ≫ base F⟦X⟧ L⟦X⟧ = base F L ≫ origin F := by
  rw [origin,base,base,origin,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (residue_map F L)))

theorem origin_id (F : Type) [Field F] : origin F ≫ base F F⟦X⟧ = 𝟙 _ := by
  rw [origin,base, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => by
    change PowerSeries.constantCoeff (algebraMap F F⟦X⟧ x) = x
    rw [PowerSeries.algebraMap_eq,PowerSeries.constantCoeff_C]))

/-- An embedded arc that lies in a given family over the disc. -/
structure Branch (g : Spec (.of C) ⟶ space p) (a : Arc p u) where
  φ : C →ₐ[F⟦X⟧] L⟦X⟧
  whole : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g = a.whole

namespace Branch
variable {a : Arc p u} (d : Branch g a)

abbrev sectionMap : Spec (.of L⟦X⟧) ⟶ Spec (.of C) :=
  Spec.map (CommRingCat.ofHom d.φ.toRingHom)

def ofMap (b : Spec (.of L⟦X⟧) ⟶ Spec (.of C)) (hb : b ≫ base F⟦X⟧ C = base F⟦X⟧ L⟦X⟧)
    (h : b ≫ g = a.whole) : Branch g a := by
  have eq := congrArg Spec.preimage hb
  rw [Spec.preimage_comp,base,Spec.preimage_map,base,Spec.preimage_map] at eq
  refine ⟨{ (Spec.preimage b).hom with
    commutes' := fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) t },?_⟩
  change Spec.map (Spec.preimage b) ≫ g = _
  rw [Spec.map_preimage,h]

omit [Module.Finite F L] in
theorem over : d.sectionMap ≫ base F⟦X⟧ C = base F⟦X⟧ L⟦X⟧ := by
  rw [sectionMap,base,base,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext d.φ.commutes))

variable [IsClosedImmersion u] [IsSeparated p] [IsSeparated g]

theorem onto : Function.Surjective d.φ := by
  haveI : IsClosedImmersion (d.sectionMap ≫ g) := by rw [show d.sectionMap ≫ g = _ from d.whole]; infer_instance
  haveI := IsClosedImmersion.of_comp d.sectionMap g
  have h := spec_surjective d.sectionMap
  rw [sectionMap,Spec.preimage_map] at h
  exact h

theorem separate {b : Arc p u} (e : Branch g b) (h : a.genericPoint ≠ b.genericPoint) :
    ∃ c, d.φ c ≠ 0 ∧ e.φ c = 0 := by
  by_contra hn
  have le : RingHom.ker e.φ.toRingHom ≤ RingHom.ker d.φ.toRingHom := by
    intro c hc
    exact show d.φ c = 0 from by_contra fun hd => hn ⟨c,hd,hc⟩
  let f := RingHom.liftOfSurjective e.φ.toRingHom e.onto ⟨d.φ.toRingHom,le⟩
  let v := Spec.map (CommRingCat.ofHom f)
  have he : v ≫ e.sectionMap = d.sectionMap := by
    rw [show v = _ from rfl,sectionMap,sectionMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r))
      (RingHom.liftOfSurjective_comp e.φ.toRingHom e.onto ⟨d.φ.toRingHom,le⟩)
  have eq : (η L ≫ v) ≫ b.whole = a.generic ≫ toDisc p := by
    rw [← a.generic_square.w, ← d.whole, ← e.whole, Category.assoc, ← Category.assoc v]
    rw [show v ≫ Spec.map (CommRingCat.ofHom e.φ.toRingHom) = _ from he]
  let w := b.generic_square.lift _ _ eq
  have hw : w ≫ b.generic = a.generic := b.generic_square.lift_snd _ _ _
  apply h
  apply Subtype.ext
  change a.generic (IsLocalRing.closedPoint (Generic L)) =
    b.generic (IsLocalRing.closedPoint (Generic L))
  rw [← hw,Scheme.Hom.comp_apply,Subsingleton.elim (w _) (IsLocalRing.closedPoint (Generic L))]

end Branch
end
end ConjectureE.Disc
