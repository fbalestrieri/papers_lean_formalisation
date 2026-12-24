import ConjectureE.CurveMap.HorizontalCoordinate
import ConjectureEGeometry.ChowCurveExtension
import ConjectureE.CurveMap.CentreImage

/-! # The divisor on a completed component of the plane chart -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Implicit.Deformation
open scoped Classical
variable {k : Type} [Field k] {U Y : Scheme.{0}}

namespace Plane
open Infinitesimal
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S]
    {b : PowerBasis R[X] S} {P : Movement b} {m : ℕ}
    {F : Type} [Field F] {a : R →+* F} (E : Division b P m a)
    (f : E.A.B →+* k) (u : U ⟶ Spec (.of S))

variable {q : fibre u (f.comp E.structureMap) ⟶ Family.line k} (h : Horizontal u (f.comp E.structureMap) q)
    {C D : Curve.{0}} (v : C.scheme ⟶ fibre u (f.comp E.structureMap))
    (j : C.scheme ⟶ D.scheme)
    (p : D.scheme ⟶ Spec (.of k)) (hp : j ≫ p = v ≫ snd u (f.comp E.structureMap))
    (w : Spec D.scheme.functionField ⟶ C.scheme) (hw : w ≫ j = genericMorphism D.scheme)

include hp hw in
theorem generic_compatible :
    (((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom)).comp (scalar S (R := R)) = (atGeneric p).comp (f.comp E.structureMap) := by
  have he := scalar_value (w ≫ v) (r := (f.comp E.structureMap))
  rw [Category.assoc,Category.assoc,← hp,← Category.assoc w j,hw] at he
  exact he

include hp hw h in
theorem generic_coordinate (l : k) :
    (Spec.preimage (w ≫ v ≫ q)).hom (Polynomial.C l) = atGeneric p l := by
  rw [← Category.assoc,horizontal_const h,Category.assoc,← hp,← Category.assoc,hw]

variable [IsOpenImmersion u] [IsOpenImmersion v] [IsClosedImmersion v]
    [IsOpenImmersion j] [IsSeparated p] [Etale q]

include hp hw h in
theorem contribution (z : D.scheme) (a' : Mark R S) (x : RationalPoint (snd u (f.comp E.structureMap)))
    (hx : Marked u (f.comp E.structureMap) a' x) :
    E.contribution f ((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom) (atStalk p z) a' = markedCoeff v j x.val z := by
  have he : ((f.comp E.structureMap)).comp a'.ev = (Spec.preimage (x.val ≫ fst u (f.comp E.structureMap) ≫ u)).hom := by
    unfold Marked at hx
    rw [hx,spec,Spec.preimage_map]
    rfl
  have hc : Centre ((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom) (atStalk p z) (((f.comp E.structureMap)).comp a'.ev) ↔
      ∃ c : Spec (.of k) ⟶ C.scheme, c ≫ v = x.val ∧ (c ≫ j) (specPoint k).val = z := by
    rw [he]
    exact centre_image u (spec (scalar S (R := R))) (spec (f.comp E.structureMap)) v j p hp w hw x.val x.property z
  unfold Division.contribution markedCoeff
  split_ifs with hc' hz hz
  · obtain ⟨c,ec,ez⟩ := hz
    subst z
    have hcq : (v ≫ q) (c (specPoint k).val) = atMap ((f.comp E.structureMap) a'.t) (specPoint k).val := by
      rw [← Scheme.Hom.comp_apply,← Category.assoc,ec,horizontal_at h hx]
    have hx' := horizontal_value h (w ≫ v)
    rw [Category.assoc,Category.assoc] at hx'
    have hL : ((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom) a'.L = (Spec.preimage (w ≫ v ≫ q)).hom
        (Polynomial.X - Polynomial.C ((f.comp E.structureMap) a'.t)) := by
      rw [Mark.L,Implicit.Deformation.line,map_sub,map_sub,hx',
        ← RingHom.comp_apply _ (scalar S),generic_compatible E f u v j p hp w hw,
        generic_coordinate E f u h v j p hp w hw]
      rfl
    rw [hL]
    exact order_difference j w hw (v ≫ q) _ _ hcq
  · exact (hz (hc.mp hc')).elim
  · exact (hc' (hc.mpr hz)).elim
  · rfl

include hp h in
theorem component_divisor [Nontrivial S] (normal : NormalStalks D.scheme)
    (hu : (f.comp E.structureMap) P.w ≠ 0) (x y : RationalPoint (snd u (f.comp E.structureMap))) (hx : Marked u (f.comp E.structureMap) P.a x)
    (hy : Marked u (f.comp E.structureMap) P.c y) :
    ∃ z : D.scheme.functionFieldˣ, ∀ t : ClosedPoint D.scheme,
      ((m+1 : ℕ) : ℤ) ∣ order D t.val z + markedCoeff v j x.val t.val - markedCoeff v j y.val t.val := by
  letI : Algebra k D.scheme.functionField := (atGeneric p).toAlgebra
  obtain ⟨w,hw⟩ := generic_lift j
  have hc := generic_compatible E f u v j p hp w hw
  have ht : Transcendental k (((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom) (Ultra.Plane.x R S)) := by
    have e := horizontal_value h (w ≫ v)
    rw [Category.assoc,Category.assoc] at e
    rw [e]
    exact generic_transcendental j w hw (v ≫ q) (generic_coordinate E f u h v j p hp w hw)
  have hn := E.nonzero f ((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom) hc ht
  refine ⟨Units.mk0 _ hn,?_⟩
  intro t
  haveI := PrincipalDegree.normal_curve_stalk_valuation D normal t.val
  have hd := E.divisor f ((Spec.preimage (w ≫ v ≫ fst u (f.comp E.structureMap) ≫ u)).hom) hc (atStalk p t.val) (stalk_base p t.val) hu hn
  rw [contribution E f u h v j p hp w hw t.val P.a x hx,
    contribution E f u h v j p hp w hw t.val P.c y hy] at hd
  exact hd

end Plane

end
end ConjectureE.CurveMap
