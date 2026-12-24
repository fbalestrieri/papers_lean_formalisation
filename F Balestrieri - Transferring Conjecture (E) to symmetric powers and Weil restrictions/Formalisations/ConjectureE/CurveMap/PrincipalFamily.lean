import ConjectureE.CurveMap.ParameterGraph
import ConjectureE.CurveMap.BoundaryDivisor

/-! # Principal divisors are finite-family relations

The graph of f/(f−1) produces the required family. On a completion finite
birational over the original curve, the two fibres give the divisor of the
pullback of f. The field norm pushes this divisor back to the original one.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.ChowFiniteOrder
open ConjectureEGeometry.FlatCurvePullback ConjectureEGeometry.PrincipalDegree

namespace ConjectureE.CurveMap
open Family ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] line_ft

variable {k : Type u} [Field k] {C W D : Curve.{u}}

/-- Determine a rational function on a graph by restriction to the
open set where the parameter was first defined. -/
theorem graph_value (j : W.scheme ⟶ D.scheme) [IsOpenImmersion j]
    (b : D.scheme ⟶ C.scheme) [IsDominant b] [IsOpenImmersion (j ≫ b)]
    (w : Spec C.scheme.functionField ⟶ W.scheme) (hw : w ≫ j ≫ b = genericMorphism C.scheme)
    (q : D.scheme ⟶ line k) (f : C.scheme.functionFieldˣ)
    (hf : f.val = coordinate (w ≫ j ≫ q) / (coordinate (w ≫ j ≫ q) - 1)) :
    pull b f.val = coordinate (genericMorphism D.scheme ≫ q) /
      (coordinate (genericMorphism D.scheme ≫ q) - 1) := by
  haveI := open_dominant j
  have e := coordinate_lift (j ≫ b) w hw (j ≫ q)
  rw [pull_comp, ← pull_spec_assoc j q, coordinate_comp] at e
  have h : pull b (coordinate (w ≫ j ≫ q)) = coordinate (genericMorphism D.scheme ≫ q) :=
    (pull j).injective e
  rw [hf, map_div₀, map_sub, map_one, h]

variable [CharZero k] (p : C.scheme ⟶ Spec (.of k)) [IsProper p]

/-- A function obtained as a parameter ratio gives the exact difference
of the two weighted fibre cycles on the original proper curve. -/
theorem graph_divisor [JacobsonSpace C.scheme]
    (j : W.scheme ⟶ D.scheme) [IsOpenImmersion j]
    (b : D.scheme ⟶ C.scheme) [LocallyOfFiniteType b] [IsSeparated b]
    [IsOpenImmersion (j ≫ b)] (q : D.scheme ⟶ line k) [IsFinite q] [Surjective q]
    (he : b ≫ p = q ≫ lineBase k)
    (w : Spec C.scheme.functionField ⟶ W.scheme) (hw : w ≫ j ≫ b = genericMorphism C.scheme)
    (f : C.scheme.functionFieldˣ)
    (hf : f.val = coordinate (w ≫ j ≫ q) / (coordinate (w ≫ j ≫ q) - 1)) :
    push b (pullCycles q (atCycle (0 : k) - atCycle (1 : k))) = Chow.principalDivisor C f := by
  obtain ⟨N,v,m,hv,hm,hs,e⟩ := complete_birational p j b
  haveI : IsOpenImmersion ((j ≫ v) ≫ m) := by rw [Category.assoc, e]; infer_instance
  haveI := open_dominant v
  haveI := LocallyOfFiniteType.jacobsonSpace (m ≫ p)
  have ho : v ≫ m ≫ p = q ≫ lineBase k := by rw [← Category.assoc, e, he]
  have hr : pull v ((Units.map (pull m) f).val) =
      coordinate (genericMorphism D.scheme ≫ q) / (coordinate (genericMorphism D.scheme ≫ q) - 1) := by
    haveI : IsOpenImmersion (j ≫ v ≫ m) := by rw [e]; infer_instance
    change ((pull v).comp (pull m)) f.val = _
    rw [← pull_comp]
    exact graph_value j (v ≫ m) w (by rw [e]; exact hw) q f hf
  rw [← push_congr e, push_comp, completed_divisor (m ≫ p) v q ho _ hr,
    push_eq_pushforward m, birational_principal p (j ≫ v) m]

/-- On every integral proper curve in characteristic zero, a principal
divisor vanishes in the finite-family quotient. -/
theorem principal_family (f : C.scheme.functionFieldˣ) :
    CH0.mk p (Chow.principalDivisor C f) = 0 := by
  letI : Algebra k C.scheme.functionField := (baseToFunctionField C p).toAlgebra
  by_cases ha : IsAlgebraic k f.val
  · rw [principalDivisor_algebraicConstant C p f ha, map_zero]
  obtain ⟨a,hd,ho,hr⟩ := generic_parameter C p f ha
  obtain ⟨W,i,t,w,hi,ht,he,hw,hwt⟩ := spread_parameter C p a ho
  obtain ⟨D,j,q,b,hj,hq,hs,hb,hjqt,hbp⟩ := complete_graph p i t he
  haveI : IsOpenImmersion (j ≫ b) := by rw [hb]; infer_instance
  haveI : LocallyOfFiniteType (b ≫ p) := by rw [hbp]; infer_instance
  haveI : IsSeparated (b ≫ p) := by rw [hbp]; infer_instance
  haveI := locallyOfFiniteType_of_comp b p
  haveI := IsSeparated.of_comp b p
  haveI := LocallyOfFiniteType.jacobsonSpace p
  have eq := graph_divisor p j b q hbp w (by rw [hb, hw]) f (by rw [hjqt, hwt, hr])
  rw [← eq, map_sub, map_sub, map_sub, integral_fiber_eq q p b hbp, sub_self]

end
end ConjectureE.CurveMap
