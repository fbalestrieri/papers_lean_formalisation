import Transfer.ExteriorProduct

/-!
# Products with a single closed point

For a fixed point y of Z, the slice X × Spec κ(y) is a closed subscheme
of X × Z. Its cycle with a varying first entry is scalar extension followed
by closed pushforward. These two operations descend to the Chow quotient.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ZeroCycles (imagePoint)
open FreeAbelianGroup (coeff)
noncomputable section

namespace ConjectureE.Transfer.Weil.Exterior

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open ZeroCycle
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    {X Y Z : Scheme.{0}}

theorem coeff_push_closed (f : X ⟶ Y) [IsClosedImmersion f] [JacobsonSpace Y]
    (x : ClosedPoint X) (z : ZeroCycle X) :
    coeff (imagePoint f x) (push f z) = coeff x z := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    change coeff _ (push f (point u)) = coeff _ (point u)
    have h : push f (point u) = point (imagePoint f u) := by
      change ConjectureEGeometry.ZeroCycles.pushforward f (ConjectureEGeometry.ZeroCycles.point u) =
          ConjectureEGeometry.ZeroCycles.point _
      rw [ConjectureEGeometry.ZeroCycles.pushforward_point,
        ConjectureEGeometry.ZeroCycles.Localization.multiplicity_closedImmersion,one_smul]
    have hi : imagePoint f u = imagePoint f x ↔ u = x :=
      ⟨fun e => Subtype.ext (f.isClosedEmbedding.injective (congrArg Subtype.val e)),
        fun e => congrArg (imagePoint f) e⟩
    simp only [h,coeff_point,hi]
  | neg z hz => rw [map_neg,map_neg,hz,map_neg]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add]

theorem coeff_push_outside (f : X ⟶ Y) [IsClosedImmersion f] [JacobsonSpace Y]
    (y : ClosedPoint Y) (hy : y.val ∉ Set.range f) (z : ZeroCycle X) :
    coeff y (push f z) = 0 := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    change coeff _ (push f (point u)) = 0
    have h : push f (point u) = point (imagePoint f u) := by
      change ConjectureEGeometry.ZeroCycles.pushforward f (ConjectureEGeometry.ZeroCycles.point u) =
          ConjectureEGeometry.ZeroCycles.point _
      rw [ConjectureEGeometry.ZeroCycles.pushforward_point,
        ConjectureEGeometry.ZeroCycles.Localization.multiplicity_closedImmersion,one_smul]
    rw [h,coeff_point,if_neg]
    exact fun e => hy ⟨u.val,congrArg Subtype.val e⟩
  | neg z hz => rw [map_neg,map_neg,hz,neg_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw,add_zero]

section
variable (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [IsProper p] [IsProper q]

/-- A pushforward over a finite extension, followed by forgetting that
extension. This includes the slice with residue field F. -/
theorem push_respects [Module.Finite k F] (u : extended F p ⟶ Y)
    [LocallyOfFiniteType u] (hu : u ≫ q = structureMap F p ≫ toBase k F)
    {z z' : ZeroCycle X} (hz : CH0.mk p z = CH0.mk p z') :
    letI := LocallyOfFiniteType.jacobsonSpace q
    CH0.mk q (push u (baseChange F p z)) = CH0.mk q (push u (baseChange F p z')) := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap F q)
  letI := projection_finite F q
  let v : extended F p ⟶ extended F q := pullback.lift u (structureMap F p) hu
  have hv : v ≫ structureMap F q = structureMap F p := pullback.lift_snd ..
  have hv' : v ≫ projection F q = u := pullback.lift_fst ..
  haveI : LocallyOfFiniteType (v ≫ structureMap F q) := by rw [hv]; infer_instance
  letI := locallyOfFiniteType_of_comp v (structureMap F q)
  have he := congrArg (CH0.transfer q F (CH0.normDescends q F))
    (congrArg (CH0.push (structureMap F p) (structureMap F q) v hv)
      (congrArg (CH0.scalarExtension F p) hz))
  rw [CH0.scalarExtension_mk,CH0.scalarExtension_mk,CH0.push_mk,CH0.push_mk] at he
  change CH0.mk q (push (projection F q) (push v _)) =
      CH0.mk q (push (projection F q) (push v _)) at he
  rw [← push_comp,← push_comp,push_congr hv'] at he
  exact he

end
section
variable {p : X ⟶ Spec (.of k)} {r : Z ⟶ Spec (.of k)} {a : Y ⟶ X} {b : Y ⟶ Z}
    (s : IsPullback a b p r) (i : Spec (.of F) ⟶ Z) (hi : i ≫ r = toBase k F)

section
omit [CharZero k]
/-- Base change of the inclusion of a closed point to the product. -/
def slice : extended F p ⟶ Y :=
  s.lift (projection F p) (structureMap F p ≫ i) (by
    rw [Category.assoc,hi]
    exact pullback.condition)

@[reassoc] theorem slice_fst : slice s i hi ≫ a = projection F p := s.lift_fst ..
@[reassoc] theorem slice_snd : slice s i hi ≫ b = structureMap F p ≫ i := s.lift_snd ..

theorem slice_square : IsPullback (slice s i hi) (structureMap F p) b i := by
  apply IsPullback.of_right _ (slice_snd s i hi) s
  rw [slice_fst,hi]
  exact IsPullback.of_hasPullback p _

instance slice_closed [IsClosedImmersion i] : IsClosedImmersion (slice s i hi) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (slice_square s i hi).flip inferInstance

end
variable [IsProper p] [IsProper a] [IsProper b] [JacobsonSpace Y]

/-- The coefficient of the slice is the product of the two weights. -/
theorem coeff_slice [IsClosedImmersion i] (y : ClosedPoint Z) (hy : ∀ t, i t = y.val)
    (x : ClosedPoint Y) (z : ZeroCycle X) :
    coeff x (push (slice s i hi) (baseChange F p z)) =
        coeff (imagePoint a x) z * coeff (imagePoint b x) (point y) := by
  classical
  let v := slice s i hi
  rw [coeff_point]
  split
  · next h =>
      have he : b x.val = i (IsLocalRing.closedPoint F) :=
        (congrArg Subtype.val h.symm).trans (hy _).symm
      obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback
        (slice_square s i hi) x.val (IsLocalRing.closedPoint F) he
      have hc : IsClosed {u} := by
        have eq : v ⁻¹' {x.val} = {u} := by
          rw [← show v u = x.val from hu,← Set.image_singleton]
          exact v.isClosedEmbedding.injective.preimage_image _
        exact eq ▸ x.property.preimage v.continuous
      let w : ClosedPoint (extended F p) := ⟨u,hc⟩
      have hw : imagePoint v w = x := Subtype.ext hu
      have ha : projection F p u = (imagePoint a x).val := by
        rw [← slice_fst s i hi,Scheme.Hom.comp_apply,hu]
        rfl
      rw [mul_one,← hw,coeff_push_closed,coeff_baseChange,hw,ha,multiplicity_closed]
  · next h =>
      rw [mul_zero]
      apply coeff_push_outside
      rintro ⟨u,hu⟩
      apply h
      apply Subtype.ext
      change y.val = b x.val
      rw [← hu,← Scheme.Hom.comp_apply,slice_snd]
      exact (hy _).symm

/-- The integral exterior product with a closed point. -/
def fixed (z : ZeroCycle X) (y : ClosedPoint Z) : ZeroCycle Y := by
  let D : Type := Z.residueField y.val
  letI : Algebra k D := (residueMap r y.val).toAlgebra
  letI : IsClosedImmersion (Z.fromSpecResidueField y.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp y.property
  exact push (slice (F := D) s (Z.fromSpecResidueField y.val) (residue_over_base r y))
    (baseChange D p z)

/-- Extend in the second coordinate by linearity. -/
def binary (z : ZeroCycle X) : ZeroCycle Z →+ ZeroCycle Y :=
  FreeAbelianGroup.lift (fixed s z)

theorem coeff_binary (z : ZeroCycle X) (w : ZeroCycle Z) (x : ClosedPoint Y) :
    coeff x (binary s z w) = coeff (imagePoint a x) z * coeff (imagePoint b x) w := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of y =>
    let D : Type := Z.residueField y.val
    letI : Algebra k D := (residueMap r y.val).toAlgebra
    letI : IsClosedImmersion (Z.fromSpecResidueField y.val) :=
      isClosed_singleton_iff_isClosedImmersion.mp y.property
    rw [binary,FreeAbelianGroup.lift_apply_of]
    exact coeff_slice (F := D) s _ (residue_over_base r y) y
      (Z.fromSpecResidueField_apply y.val) x z
  | neg z hz => rw [map_neg,map_neg,hz,map_neg,mul_neg]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,mul_add]

variable (q : Y ⟶ Spec (.of k)) [IsProper q] [IsProper r]

omit [IsProper a] [IsProper b] in
theorem binary_respects (ha : a ≫ p = q) {z z' : ZeroCycle X}
    (hz : CH0.mk p z = CH0.mk p z') (w : ZeroCycle Z) :
    CH0.mk q (binary s z w) = CH0.mk q (binary s z' w) := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of y =>
    let D : Type := Z.residueField y.val
    letI : Algebra k D := (residueMap r y.val).toAlgebra
    letI : Module.Finite k D := residueMap_finite r y
    letI : IsClosedImmersion (Z.fromSpecResidueField y.val) :=
      isClosed_singleton_iff_isClosedImmersion.mp y.property
    let v := slice (F := D) s (Z.fromSpecResidueField y.val) (residue_over_base r y)
    have hv : v ≫ q = structureMap D p ≫ toBase k D := by
      rw [← ha,← Category.assoc,slice_fst]
      exact pullback.condition
    rw [binary,binary,FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of]
    exact push_respects p q v hv hz
  | neg z hz => rw [map_neg,map_neg,hz,map_neg,map_neg]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]

end
end ConjectureE.Transfer.Weil.Exterior
