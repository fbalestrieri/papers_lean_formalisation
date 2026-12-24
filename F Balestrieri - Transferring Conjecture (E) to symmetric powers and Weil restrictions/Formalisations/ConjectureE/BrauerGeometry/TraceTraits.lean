import ConjectureE.Hensel.HenselPoints

/-! # A pair of successive inertia actions on a two-stage arc -/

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

/-- A Henselian valuation ring with an involution trivial on the residue field. -/
structure Trait (k : Type) [Field k] where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [vr : ValuationRing R]
  [hensel : HenselianLocalRing R]
  [base : Algebra k R]
  E : Type
  [field : Field E]
  [frac : Algebra R E]
  [fr : IsFractionRing R E]
  [alg : Algebra k E]
  [scalarCompatibility : IsScalarTower k R E]
  σ : R ≃ₐ[k] R
  τ : Gal(E/k)
  square : ∀ a, σ (σ a) = a
  fixed : ∀ a, IsLocalRing.residue R (σ a) = IsLocalRing.residue R a
  extends_to : ∀ a, algebraMap R E (σ a) = τ (algebraMap R E a)

attribute [instance] Trait.ring Trait.dom Trait.vr Trait.hensel Trait.base Trait.field
  Trait.frac Trait.fr Trait.alg Trait.scalarCompatibility

/-- On the outer trait σ changes the sign of the outer parameter, and
ρ changes the sign of the inner one via the coefficient field. -/
structure TwoStep (k : Type) [Field k] where
  inner : Trait k
  outer : Trait k
  reduce : outer.R →ₐ[k] inner.E
  const : inner.E →ₐ[k] outer.R
  retract : ∀ a, reduce (const a) = a
  fixed_const : ∀ a, outer.σ (const a) = const a
  ρ : outer.R ≃ₐ[k] outer.R
  υ : Gal(outer.E/k)
  extends_to : ∀ a, algebraMap outer.R outer.E (ρ a) = υ (algebraMap outer.R outer.E a)
  change : ∀ a, reduce (ρ a) = inner.τ (reduce a)
  change_const : ∀ a, ρ (const a) = const (inner.τ a)
  comm : ∀ a, outer.σ (ρ a) = ρ (outer.σ a)
  square : ∀ a, ρ (ρ a) = a
  scalars : ∀ (a : k) (b : inner.E), b^2 = algebraMap k inner.E a →
    ∃ t : k, algebraMap k inner.E t = b

end
end ConjectureE.BrauerGeometry.Trace
