import ConjectureEGeometry.ChowFiniteEtalePullback
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Fibre lengths and component maps over an integral curve

Flat base change multiplies the order of an element by the length of the local
fibre. For a finite flat cover, each reduced component maps dominantly to the
curve and carries the pullback of its rational functions.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.FlatCurvePullback
noncomputable section
universe u

/-- The residue fibre of the local homomorphism at a point of the source. -/
abbrev localFibreIdeal {X Y : Scheme.{u}} (p : Y ⟶ X) (y : Y) :=
  (maximalIdeal (X.presheaf.stalk (p y))).map (p.stalkMap y).hom

def fibreLength {X Y : Scheme.{u}} (p : Y ⟶ X) (y : Y) : ℕ :=
  (Module.length (Y.presheaf.stalk y) ((Y.presheaf.stalk y) ⧸ localFibreIdeal p y)).toNat

/-- Flat base change for the length of a principal quotient. -/
theorem ord_flat {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] (a : R) :
    Ring.ord S (algebraMap R S a) = Ring.ord R a *
      Module.length S (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  have ideals : (Ideal.span {a}).map (algebraMap R S) = Ideal.span {algebraMap R S a} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Ideal.span {a})
  rw [Ring.ord, ← ideals, e.toLinearEquiv.length_eq, IsLocalRing.length_baseChange, Ring.ord]

variable {C : Curve.{u}} {Z : Scheme.{u}} (f : Z ⟶ C.scheme) [IsFinite f] [Flat f]

omit [Flat f] in
local instance locallyOfFinitePresentation : LocallyOfFinitePresentation f := by
  constructor
  intro U hU V hV e
  let g := f.appLE U V e
  letI : Algebra Γ(C.scheme, U) Γ(Z, V) := g.hom.toAlgebra
  haveI : IsNoetherianRing Γ(C.scheme, U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : Algebra.FiniteType Γ(C.scheme, U) Γ(Z, V) := f.finiteType_appLE hU hV e
  change Algebra.FinitePresentation Γ(C.scheme, U) Γ(Z, V)
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

abbrev componentMap (T : irreducibleComponents Z) := componentι T ≫ f

local instance componentFinite (T : irreducibleComponents Z) : IsFinite (componentMap f T) :=
  inferInstanceAs (IsFinite (componentι T ≫ f))

local instance componentDominant (T : irreducibleComponents Z) : IsDominant (componentMap f T) := by
  letI := EtaleCurvePullback.sourceNoetherian f
  obtain ⟨O, ho, hn, hs⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ T.property
  refine ⟨((f.isOpenMap O ho).dense (hn.image f)).mono ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨y, hs hy⟩, rfl⟩

local instance componentSurjective (T : irreducibleComponents Z) : Surjective (componentMap f T) :=
  surjective_of_isDominant_of_isClosed_range _ (componentMap f T).isClosedMap.isClosed_range

abbrev coverCurve (T : irreducibleComponents Z) : Curve where
  scheme := componentScheme T
  noetherian := by letI := EtaleCurvePullback.sourceNoetherian f; infer_instance
  dimension := dimension_of_curve_cover (componentMap f T)

abbrev coverFunction (T : irreducibleComponents Z) (q : C.scheme.functionFieldˣ) :
    (coverCurve f T).scheme.functionFieldˣ :=
  Units.map (functionFieldPullback (C := C) (D := coverCurve f T) (componentMap f T)) q

end
end ConjectureEGeometry.FlatCurvePullback
