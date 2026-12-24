import ConjectureE.BrauerGeometry.TraceGeneration

/-! # A single local point acts by the fundamental cycle of its marked fibre -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.GeometricModels
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.CorrespondenceCycles
open Infinitesimal SheafLift NumberField
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]
open ConjectureEGeometry.FlatCurvePullback
attribute [local instance] extend_finite extend_flat extend_lfp

variable [NumberField k] {p : X ⟶ space k} {s : V ⟶ space k} [IsProper p] [IsProper s]
    (v : Place k)

def pointClass (s : V ⟶ space k) [IsProper s] (x : space v.FieldAt ⟶ localScheme s v)
    (hx : x ≫ Adelic.over s v = 𝟙 _) : Local s v :=
  letI := LocallyOfFiniteType.jacobsonSpace (Adelic.over s v)
  haveI := isClosedImmersion_of_comp_eq_id _ _ hx
  localClass s v (ofFieldPoint x)

theorem at_point (A : FlatDiagram s p) (x : space v.FieldAt ⟶ localScheme s v)
    (hx : x ≫ Adelic.over s v = 𝟙 _) (h : T ⟶ space v.FieldAt) [IsFinite h]
    (u : T ⟶ A.source)
    (cart : IsPullback u h A.left (x ≫ ZeroCycle.projection v.FieldAt s))
    (y : T ⟶ localScheme p v) [IsClosedImmersion y]
    (hy : y ≫ Adelic.over p v = h) (he : y ≫ ZeroCycle.projection v.FieldAt p = u ≫ A.right) :
    letI := LocallyOfFiniteType.jacobsonSpace (Adelic.over p v)
    A.atPlace v (pointClass v s x hx) =
      localClass p v (push y (pullCycles h (point (specPoint v.FieldAt)))) := by
  let q := A.left ≫ s
  let π := extendMap v.FieldAt q s A.left rfl
  let e := extendMap v.FieldAt q p A.right A.over
  have sq := (extendMap_square v.FieldAt q s A.left rfl).flip
  let j := sq.lift u (h ≫ x) (by rw [cart.w,Category.assoc])
  have pb : IsPullback j h π x := cart.of_right' sq
  have hj : j ≫ ZeroCycle.projection v.FieldAt q = u := sq.lift_fst _ _ _
  haveI : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id _ _ hx
  haveI : IsClosedImmersion j := MorphismProperty.of_isPullback pb.flip inferInstance
  haveI := LocallyOfFiniteType.jacobsonSpace (Adelic.over p v)
  haveI := LocallyOfFiniteType.jacobsonSpace (Adelic.over s v)
  haveI := LocallyOfFiniteType.jacobsonSpace (Adelic.over q v)
  haveI : LocallyOfFiniteType e := extendMap_ft _ _ _ _ _
  have h₁ : j ≫ e = y := by
    apply pullback.hom_ext
    · change _ ≫ ZeroCycle.projection v.FieldAt p = _
      rw [Category.assoc,extendMap_fst,← Category.assoc,hj]
      exact he.symm
    · change _ ≫ Adelic.over p v = _
      rw [Category.assoc,extendMap_snd,← extendMap_snd v.FieldAt q s A.left rfl,
        ← Category.assoc,pb.w,Category.assoc,hx,Category.comp_id]
      exact hy.symm
  subst y
  have act (z : ZeroCycle (localScheme q v)) :
      localPush q p A.right A.over v (localClass q v z) = localClass p v (push e z) :=
    localPush_quotient q p A.right A.over v (CH0.mk _ z)
  change localPush q p A.right A.over v
    (localPull s q A.left rfl v (localClass s v (ofFieldPoint x))) = _
  rw [localPull_class,act,ofFieldPoint,push_eq_pushforward x,pull_closed_push _ _ _ _ pb.flip,
    ← push_eq_pushforward j,← push_comp]

end
end ConjectureE.GeometricModels
