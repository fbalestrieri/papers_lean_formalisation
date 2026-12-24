import ConjectureE.CurveMap.GenericParameter
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

/-! # Divisors on completed families

Pushing the pullback of [0] − [1] into any separated integral completion
of a finite cover of the affine line gives a principal divisor.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.Chow ConjectureEGeometry.FlatCurvePullback
open ConjectureEGeometry.ChowFiniteOrder
namespace ConjectureE.CurveMap
open Family ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

section Open
variable {C D : Curve.{u}} (j : C.scheme ⟶ D.scheme) [IsOpenImmersion j]

theorem order_open [IsDominant j] (x : C.scheme) (f : D.scheme.functionFieldˣ) :
    order C x (Units.map (pull j) f) = order D (j x) f := by
  let R := D.scheme.presheaf.stalk (j x)
  let S := C.scheme.presheaf.stalk x
  letI : Algebra R S := (j.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  haveI : Module.Flat R S := Flat.stalkMap j x
  haveI : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap j x
  haveI : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap j x
  apply congrArg WithZero.log
  exact ordFrac_map_of_maximalIdeal (pull j) (pull_stalk j x)
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)) f.val

variable [JacobsonSpace D.scheme]

abbrev openPoint (x : ClosedPoint C.scheme) : ClosedPoint D.scheme :=
  ⟨j x.val, j.closePoints_subset_preimage_closedPoints x.property⟩

theorem push_point_open (x : ClosedPoint C.scheme) :
    push j (point x) = point (openPoint j x) := by
  rw [push_point, show fieldDegree (j.residueFieldMap x.val).hom = 1 from
    degreeAt_immersion j x.val, one_smul]

theorem coeff_open (x : ClosedPoint C.scheme) (z : ZeroCycle C.scheme) :
    FreeAbelianGroup.coeff (openPoint j x) (push j z) = FreeAbelianGroup.coeff x z := by
  classical
  suffices h : (FreeAbelianGroup.coeff (openPoint j x)).comp (push j) =
    FreeAbelianGroup.coeff x from DFunLike.congr_fun h z
  apply FreeAbelianGroup.lift_ext
  intro y
  change FreeAbelianGroup.coeff _ (push j (point y)) = FreeAbelianGroup.coeff _ (point y)
  have inj : Function.Injective (openPoint j) := fun _ _ h =>
    Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))
  rw [push_point_open]
  change FreeAbelianGroup.toFinsupp (.of _) _ = FreeAbelianGroup.toFinsupp (.of _) _
  simp only [FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply, inj.eq_iff]

theorem coeff_boundary (y : ClosedPoint D.scheme) (hy : y.val ∉ Set.range j)
    (z : ZeroCycle C.scheme) : FreeAbelianGroup.coeff y (push j z) = 0 := by
  classical
  suffices h : (FreeAbelianGroup.coeff y).comp (push j) = 0 from DFunLike.congr_fun h z
  apply FreeAbelianGroup.lift_ext
  intro x
  change FreeAbelianGroup.coeff _ (push j (point x)) = 0
  rw [push_point_open]
  change FreeAbelianGroup.toFinsupp (.of _) _ = 0
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply, if_neg]
  exact fun h => hy ⟨x.val, congrArg Subtype.val h⟩

theorem push_open_divisor [IsDominant j] (r : D.scheme.functionFieldˣ)
    (h : ∀ y, y ∉ Set.range j → order D y r = 0) :
    push j (principalDivisor C (Units.map (pull j) r)) = principalDivisor D r := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  rw [principalDivisor_coeff]
  change FreeAbelianGroup.coeff y (push j _) = _
  by_cases hy : y.val ∈ Set.range j
  · obtain ⟨x,hx⟩ := hy
    have hc : x ∈ closedPoints C.scheme :=
      preimage_closedPoints_subset j.isOpenEmbedding.injective j.continuous
        (show j x ∈ closedPoints D.scheme from hx ▸ y.property)
    have e : y = openPoint j ⟨x,hc⟩ := Subtype.ext hx.symm
    rw [e, coeff_open]
    exact (principalDivisor_coeff C _ _).trans (order_open j x r)
  · rw [coeff_boundary j _ hy, h y.val hy]

end Open

section Parameter

variable {k : Type u} [Field k] {C D : Curve.{u}}
    (p : D.scheme ⟶ Spec (.of k)) [IsSeparated p]
    (j : C.scheme ⟶ D.scheme) [IsOpenImmersion j] [IsDominant j]
    (q : C.scheme ⟶ line k) [IsFinite q] [Surjective q]
    (over : j ≫ p = q ≫ lineBase k)

/-- On the original curve, the ratio cuts out the two special fibres
with their scheme-theoretic multiplicities. -/
theorem parameter_ratio :
    ∃ a : C.scheme.functionFieldˣ,
      a.val = coordinate (genericMorphism C.scheme ≫ q) /
        (coordinate (genericMorphism C.scheme ≫ q) - 1) ∧
      principalDivisor C a = pullCycles q (atCycle (0 : k) - atCycle (1 : k)) := by
  obtain ⟨r, hr, h⟩ := line_ratio k
  haveI := flat_of_integral q
  refine ⟨Units.map (pull q) r, ?_, ?_⟩
  · change pull q r.val = _
    rw [hr, ← pull_spec, coordinate_comp, map_div₀, map_sub, map_one]
  · rw [← h]
    exact divisor_pull (C := lineCurve k) (D := C) q r

include over in
/-- Order comparison on the open curve and the boundary, for a specified
rational function with the required generic value. -/
theorem completed_divisor [JacobsonSpace D.scheme] (r : D.scheme.functionFieldˣ)
    (hr : pull j r.val = coordinate (genericMorphism C.scheme ≫ q) /
        (coordinate (genericMorphism C.scheme ≫ q) - 1)) :
    push j (pullCycles q (atCycle (0 : k) - atCycle (1 : k))) = principalDivisor D r := by
  obtain ⟨a, ha, e⟩ := parameter_ratio q
  have eq : a = Units.map (pull j) r := Units.ext (ha.trans hr.symm)
  rw [← e, eq]
  apply push_open_divisor j
  obtain ⟨w, hw⟩ := generic_lift j
  intro y hy
  apply order_boundary p j q over w hw y hy
  apply (pull j).injective
  rw [map_div₀, map_sub, map_one, coordinate_lift j w hw, hr]

include over in
theorem completed_divisor_exists [JacobsonSpace D.scheme] :
    ∃ r : D.scheme.functionFieldˣ,
      push j (pullCycles q (atCycle (0 : k) - atCycle (1 : k))) = principalDivisor D r := by
  obtain ⟨a,ha,_⟩ := parameter_ratio q
  let e := RingEquiv.ofBijective (pull j) (pull_open_bijective j)
  refine ⟨Units.map e.symm.toMonoidHom a, completed_divisor p j q over _ ?_⟩
  exact (e.apply_symm_apply a.val).trans ha

end Parameter
end
end ConjectureE.CurveMap
