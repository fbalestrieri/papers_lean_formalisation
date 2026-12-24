import Transfer.BirationalLines

/-! # Chow pushforward for a proper envelope with line-connected fibres -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

variable {f : Y ⟶ X} [IsProper f] (p : X ⟶ space k) [IsProper p] [JacobsonSpace Y]

theorem FibreLines.point_eq (H : FibreLines f) (x y : space K ⟶ Y)
    [LocallyOfFiniteType x] [LocallyOfFiniteType y] (he : x ≫ f = y ≫ f) :
    CH0.mk (f ≫ p) (ofFieldPoint x) = CH0.mk (f ≫ p) (ofFieldPoint y) := by
  obtain ⟨z,hx,hy⟩ := H K x y he
  haveI : LocallyOfFiniteType (z ≫ f) := by rw [← hx.eq]; infer_instance
  haveI := locallyOfFiniteType_of_comp z f
  exact (hx.class_eq p).trans (hy.class_eq p).symm

/-- Extending the residue field multiplies the cycle by the extension degree. -/
theorem point_scalar {L : Type} [Field L] (a : space K ⟶ Y)
    [LocallyOfFiniteType a] (b : space L ⟶ space K) [LocallyOfFiniteType b] :
    ofFieldPoint (b ≫ a) = fieldDegree (Spec.preimage b).hom • ofFieldPoint a := by
  rw [← push_ofFieldPoint,eq_spec (ofFieldPoint b),degree_ofFieldPoint,Category.comp_id,
    map_zsmul,natCast_zsmul]
  rfl

/-- The different lifts of each closed point have equal Chow class, and
changing its residue field introduces precisely the pushforward weight. -/
theorem FibreLines.left_inverse (H : FibreLines f) (s : Envelope f)
    [JacobsonSpace X] : ∃ t : ZeroCycle X →+ CH0 (f ≫ p),
      ∀ z, t (push f z) = CH0.mk (f ≫ p) z := by
  choose a ha using fun x : ClosedPoint X =>
    s (X.residueField x.val) (X.fromSpecResidueField x.val)
  haveI (x : ClosedPoint X) : IsClosedImmersion (a x) := by
    haveI : IsClosedImmersion (a x ≫ f) := by
      rw [ha]
      exact isClosed_singleton_iff_isClosedImmersion.mp x.property
    exact IsClosedImmersion.of_comp (a x) f
  let t : ZeroCycle X →+ CH0 (f ≫ p) :=
    FreeAbelianGroup.lift fun x => CH0.mk (f ≫ p) (ofFieldPoint (a x))
  have ht (x : ClosedPoint X) :
      t (point x) = CH0.mk (f ≫ p) (ofFieldPoint (a x)) :=
    FreeAbelianGroup.lift_apply_of _ x
  refine ⟨t,?_⟩
  suffices t.comp (push f) = CH0.mk (f ≫ p) from fun z => DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro y
  let x : ClosedPoint X := ⟨f y.val,f.closePoints_subset_preimage_closedPoints y.property⟩
  let b := Spec.map (f.residueFieldMap y.val)
  let c := Y.fromSpecResidueField y.val
  haveI : IsClosedImmersion c := isClosed_singleton_iff_isClosedImmersion.mp y.property
  have hb : b ≫ X.fromSpecResidueField x.val = c ≫ f :=
    f.SpecMap_residueFieldMap_fromSpecResidueField y.val
  haveI : LocallyOfFiniteType (b ≫ X.fromSpecResidueField x.val) := by rw [hb]; infer_instance
  haveI := locallyOfFiniteType_of_comp b (X.fromSpecResidueField x.val)
  have he : (b ≫ a x) ≫ f = c ≫ f := by rw [Category.assoc,ha,hb]
  have h := H.point_eq p _ _ he
  rw [point_scalar,map_nsmul,show Spec.preimage b = f.residueFieldMap y.val from
    Spec.preimage_map _,of_residue_point (f ≫ p) y] at h
  change t (push f (point y)) = _
  rw [push_point,map_nsmul,ht]
  exact h

omit [JacobsonSpace Y] in
theorem FibreLines.chow [CharZero k] (H : FibreLines f) (s : Envelope f) :
    Function.Bijective (CH0.push (f ≫ p) p f rfl) := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  haveI := LocallyOfFiniteType.jacobsonSpace (f ≫ p)
  obtain ⟨t,ht⟩ := H.left_inverse p s
  obtain ⟨u,hu⟩ := s.descend (f ≫ p) p rfl (AddMonoidHom.id _) (by
    intro z hz
    rw [AddMonoidHom.id_apply,← ht,hz,map_zero])
  exact ⟨Function.LeftInverse.injective (g := u) hu,s.chow _ _ rfl⟩

end
end ConjectureE.Transfer.Birational
