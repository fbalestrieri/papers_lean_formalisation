import ConjectureE.SymmetricModels.CorrespondenceEnvelope

/-! # Chow groups and proper envelopes with line-connected fibres

The criterion below uses two affine lines through a common point.
It applies to a smooth blow-up and persists under arbitrary pullback.
-/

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

/-- A line between two K-points, constant along the projection to X. -/
def Linked (f : Y ⟶ X) (x y : space K ⟶ Y) : Prop :=
  ∃ h : line K ⟶ Y, atMap (0 : K) ≫ h = x ∧ atMap (1 : K) ≫ h = y ∧
    h ≫ f = lineBase K ≫ x ≫ f

/-- Two points in the same fibre can be joined via two lines. -/
def FibreLines (f : Y ⟶ X) : Prop :=
  ∀ (K : Type) [Field K] (x y : space K ⟶ Y), x ≫ f = y ≫ f →
    ∃ z, Linked f x z ∧ Linked f y z

variable {f : Y ⟶ X} {x y : space K ⟶ Y}

theorem Linked.refl (f : Y ⟶ X) (x : space K ⟶ Y) : Linked f x x :=
  ⟨lineBase K ≫ x, by rw [← Category.assoc,at_base,Category.id_comp],
    by rw [← Category.assoc,at_base,Category.id_comp],Category.assoc ..⟩

theorem Linked.eq (h : Linked f x y) : x ≫ f = y ≫ f := by
  obtain ⟨u,_,rfl,hu⟩ := h
  rw [Category.assoc,hu,← Category.assoc,at_base,Category.id_comp]

theorem Linked.change {g : T ⟶ S} {i : S ⟶ X} {j : T ⟶ Y}
    (sq : IsPullback j g f i) {a b : space K ⟶ T}
    (h : Linked f (a ≫ j) (b ≫ j)) (he : a ≫ g = b ≫ g) :
    Linked g a b := by
  obtain ⟨u,h₀,h₁,hu⟩ := h
  have E : u ≫ f = (lineBase K ≫ a ≫ g) ≫ i := by
    rw [hu,Category.assoc,Category.assoc,sq.w,Category.assoc]
  refine ⟨sq.lift _ _ E,?_,?_,sq.lift_snd ..⟩
  · apply sq.hom_ext
    · rw [Category.assoc,sq.lift_fst,h₀]
    · rw [Category.assoc,sq.lift_snd,← Category.assoc,at_base,Category.id_comp]
  apply sq.hom_ext
  · rw [Category.assoc,sq.lift_fst,h₁]
  · rw [Category.assoc,sq.lift_snd,← Category.assoc,at_base,Category.id_comp,he]

theorem FibreLines.change (H : FibreLines f) {g : T ⟶ S} {i : S ⟶ X} {j : T ⟶ Y}
    (sq : IsPullback j g f i) : FibreLines g := by
  intro L _ a b e
  have h : (a ≫ j) ≫ f = (b ≫ j) ≫ f := by
    rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,e,Category.assoc]
  obtain ⟨z,ha,hb⟩ := H L _ _ h
  have hz : z ≫ f = (a ≫ g) ≫ i := by rw [← ha.eq,Category.assoc,sq.w,Category.assoc]
  refine ⟨sq.lift _ _ hz,Linked.change sq ?_ (sq.lift_snd ..).symm,
    Linked.change sq ?_ (e.symm.trans (sq.lift_snd ..).symm)⟩
  · rwa [sq.lift_fst]
  rwa [sq.lift_fst]

attribute [local instance] at_closed line_ft polynomial_free polynomial_finite
  parameter_finite parameter_flat

/-- An affine line over a finite extension gives a rational equivalence
over the ground field, with the original residue multiplicities. -/
theorem line_equal (q : Y ⟶ space k) [IsProper q] [Algebra k K] [Module.Finite k K]
    (u : line K ⟶ Y) (hu : u ≫ q = lineBase K ≫ toBase k K)
    [JacobsonSpace Y] [LocallyOfFiniteType u] :
    CH0.mk q (ofFieldPoint (atMap (0 : K) ≫ u)) =
      CH0.mk q (ofFieldPoint (atMap (1 : K) ≫ u)) := by
  letI := Polynomial.algebra k K
  have he : u ≫ q = parameter k K[X] ≫ lineBase k :=
    hu.trans (line_cartesian k K).w
  have H := flat_fiber_eq (parameter k K[X]) q u he
  rw [pull_atCycle,pull_atCycle,map_zero,map_one,atCycle,atCycle,← push_eq_pushforward,
    ← push_eq_pushforward,← push_comp,← push_comp] at H
  exact H

theorem Linked.class_eq (p : X ⟶ space k) [IsProper p] [IsProper f] [JacobsonSpace Y]
    [LocallyOfFiniteType x] [LocallyOfFiniteType y] (h : Linked f x y) :
    CH0.mk (f ≫ p) (ofFieldPoint x) = CH0.mk (f ≫ p) (ofFieldPoint y) := by
  obtain ⟨u,h₀,h₁,hu⟩ := h
  let a := Spec.preimage (x ≫ f ≫ p)
  letI : Algebra k K := a.hom.toAlgebra
  have hx : x ≫ f ≫ p = toBase k K := (Spec.map_preimage _).symm
  haveI : Module.Finite k K := (IsFinite.SpecMap_iff a).mp (by
    rw [← show x ≫ f ≫ p = Spec.map a from hx,isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance)
  have he : u ≫ f ≫ p = lineBase K ≫ toBase k K := by
    rw [← Category.assoc,hu,Category.assoc,Category.assoc,hx]
  haveI : IsFinite (toBase k K) := finite_over_base
  haveI : LocallyOfFiniteType (u ≫ f ≫ p) := by rw [he]; infer_instance
  haveI := locallyOfFiniteType_of_comp u (f ≫ p)
  have H := line_equal (f ≫ p) u he
  unfold ofFieldPoint at H
  rw [push_congr h₀,push_congr h₁] at H
  exact H

end
end ConjectureE.Transfer.Birational
