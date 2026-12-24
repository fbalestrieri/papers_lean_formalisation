import ConjectureEGeometry.PrincipalBaseChangeBranchStalks
import ConjectureEGeometry.PrincipalBaseChangeComponentCoefficients

/-! # Computing the order of a pulled-back fraction

For a dominant morphism of curves, a presentation of a rational function in
the stalk downstairs gives a numerator and denominator for computing its order
upstairs. A sum over the components through a point can be written as a sum
over a subtype.
-/
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ConjectureEGeometry.PrincipalBaseChange
open PrincipalOrders ZeroCycles ZeroCycles.Localization
noncomputable section
universe u

/-- The order on the target of an injective function-field pullback can be computed from any
presentation in the source stalk. -/
theorem component_order_of_fraction {C D : Curve.{u}} (p : D.scheme ⟶ C.scheme) [IsDominant p]
    (y : D.scheme) (q : C.scheme.functionFieldˣ) (a b : C.scheme.presheaf.stalk (p y))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (eq : algebraMap _ C.scheme.functionField a / algebraMap _ C.scheme.functionField b = q.val) :
    order D y (Units.map (functionFieldPullback p) q) = ordDifference (D.scheme.presheaf.stalk y)
      (p.stalkMap y a) (p.stalkMap y b) := by
  let φ := functionFieldPullback (D := D) (C := C) p
  have ne (r : C.scheme.presheaf.stalk (p y)) (hr : r ≠ 0) : p.stalkMap y r ≠ 0 := by
    intro h
    apply hr
    apply IsFractionRing.injective _ C.scheme.functionField
    apply φ.injective
    change functionFieldPullback p (algebraMap _ C.scheme.functionField r) = _
    rw [functionFieldPullback_stalk p y, h, map_zero, map_zero, map_zero]
  change WithZero.log (Ring.ordFrac _ (functionFieldPullback p q.val)) = _
  rw [← eq, map_div₀, functionFieldPullback_stalk p y, functionFieldPullback_stalk p y,
    log_ordFrac_div (ne _ ha) (ne _ hb)]

variable {k : Type u} [Field k] [CharZero k] (F : Type u) [Field F] [Algebra k F]
    (C : Curve.{u}) (g : C.scheme ⟶ Spec (.of k)) [LocallyOfFiniteType g]

theorem sum_dite_subtype {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P]
    (H : (i : I) → P i → ℤ) :
    ∑ i, (if h : P i then H i h else 0) = ∑ t : Subtype P, H t.val t.property := by
  let z (i : I) := if h : P i then H i h else 0
  have ep (i : Subtype P) : z i.val = H i.val i.property := dif_pos i.property
  have en (i : {i // ¬P i}) : z i.val = 0 := dif_neg i.property
  have ee := (Fintype.sum_subtype_add_sum_subtype P z).symm
  simpa only [ep, en, Finset.sum_const_zero, add_zero] using ee

end
end ConjectureEGeometry.PrincipalBaseChange
