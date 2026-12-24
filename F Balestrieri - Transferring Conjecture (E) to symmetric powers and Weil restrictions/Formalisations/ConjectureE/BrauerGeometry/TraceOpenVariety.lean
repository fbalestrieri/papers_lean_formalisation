import ConjectureE.BrauerGeometry.TraceProjective
import ConjectureE.BrauerGeometry.TraceTorsion

/-! # Geometric and arithmetic properties of distinct tuples -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open ProjectiveSpace
open TopologicalSpace
variable {V : Scheme.{0}} {p : X ⟶ space k} {s : V ⟶ space k} {m d n : ℕ}

theorem integral_open [GeometricallyIntegral p] (i : T ⟶ X)
    [IsOpenImmersion i] [Nonempty T] : GeometricallyIntegral (i ≫ p) := by
  constructor
  intro L hL b Z j v sq
  haveI : Surjective b := ⟨fun _ => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ _⟩⟩
  haveI : Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  haveI : Nonempty Z := ⟨(Surjective.surj (f := j) (Classical.arbitrary T)).choose⟩
  let t := (IsPullback.of_hasPullback p b)
  let a := t.lift (j ≫ i) v (by rw [Category.assoc]; exact sq.w)
  have he : IsPullback a j (pullback.fst p b) i := by
    refine IsPullback.of_right ?_ (t.lift_fst ..) t.flip
    rw [show a ≫ pullback.snd p b = v from t.lift_snd ..]
    exact sq.flip
  haveI : IsOpenImmersion a := MorphismProperty.of_isPullback he.flip inferInstance
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) L b
  exact isIntegral_of_isOpenImmersion a

include p in
theorem dimension_two [CharZero k] [SmoothOfRelativeDimension d p] [Nonempty X]
    (hd : 2 ≤ d) : 2 ≤ topologicalKrullDim X := by
  rw [SmoothDimension.field_dimension (n := d) p]
  exact_mod_cast hd

theorem nontrivial_two (h : 2 ≤ topologicalKrullDim X) : Nontrivial X := by
  by_contra! e
  haveI : DiscreteTopology X := inferInstance
  have le := h.trans (topologicalKrullDim_zero_of_discreteTopology X)
  norm_num at le

namespace Configuration
variable [CharZero k] (D : Symmetric.Ordered p s (Fin m))

theorem nonempty (hp : Variety p) (dim : 2 ≤ topologicalKrullDim X)
    {i j : Fin m} (h : i ≠ j) : Nonempty D.U := by
  haveI := nontrivial_two dim
  haveI := hp.integral p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  obtain ⟨A,a,ha,e,-,-⟩ := Symmetric.Arcs.two_actions p i j h 1 (.inl rfl)
  exact ⟨D.lift _ a e ha (IsLocalRing.closedPoint A.outer.E)⟩

omit [CharZero k] in
theorem open_variety (hp : Variety p) (hm : 0 < m) [Nonempty D.U] :
    Smooth (D.j ≫ D.b) ∧ GeometricallyIntegral (D.j ≫ D.b) ∧
    IsSeparated (D.j ≫ D.b) ∧ QuasiCompact (D.j ≫ D.b) := by
  have H := ordered_variety D.product hp hm
  haveI := H.smooth
  haveI := H.geometricallyIntegral
  haveI := H.proper D.b
  haveI : IsNoetherian D.P :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian D.b
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace D.b }
  exact ⟨inferInstance,integral_open D.j,inferInstance,inferInstance⟩

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
