import ConjectureEGeometry.PrincipalOrders
import Mathlib.RingTheory.LocalRing.Length

/-! # Orders under flat local maps and pullback of rational functions

A flat local map preserves orders when the extended maximal ideal is the
maximal ideal of the target. For a dominant morphism of curves, pullback on
function fields agrees with the maps on stalks.
-/
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace ConjectureEGeometry.PrincipalBaseChange
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]

theorem ord_algebraMap_of_maximalIdeal
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (a : R) :
    Ring.ord S (algebraMap R S a) = Ring.ord R a := by
  have ideals : (Ideal.span {a}).map (algebraMap R S) = Ideal.span {algebraMap R S a} := by rw [Ideal.map_span, Set.image_singleton]
  haveI : IsSimpleModule S (S ⧸ maximalIdeal S) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal S))
  have equiv := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Ideal.span {a})
  rw [Ring.ord, ← ideals, equiv.toLinearEquiv.length_eq, IsLocalRing.length_baseChange, h,
    Module.length_eq_one S (S ⧸ maximalIdeal S), mul_one, Ring.ord]

variable [IsDomain R] [IsDomain S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Ring.KrullDimLE 1 R] [Ring.KrullDimLE 1 S]
    {K E : Type*} [Field K] [Field E] [Algebra R K] [Algebra S E] [IsFractionRing R K] [IsFractionRing S E]

/-- The order on arbitrary fractions commutes with the compatible map of
fraction fields. This includes singular one-dimensional local domains. -/
theorem ordFrac_map_of_maximalIdeal (φ : K →+* E)
    (commutes : ∀ a : R, φ (algebraMap R K a) = algebraMap S E (algebraMap R S a))
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (x : K) :
    Ring.ordFrac S (φ x) = Ring.ordFrac R x := by
  have onElements (a : R) : Ring.ordFrac S (φ (algebraMap R K a)) = Ring.ordFrac R (algebraMap R K a) := by
    by_cases ha : a = 0
    · simp [ha]
    have hb : algebraMap R S a ≠ 0 := by
      intro hz
      apply ha
      apply IsFractionRing.injective R K
      apply φ.injective
      rw [commutes, hz, map_zero, map_zero, map_zero]
    rw [commutes, Ring.ordFrac_eq_ord S hb, Ring.ordFrac_eq_ord R ha,
      Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_iff_ne_zero.mpr hb),
      Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_iff_ne_zero.mpr ha), ord_algebraMap_of_maximalIdeal h]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀, map_div₀, map_div₀, onElements, onElements]

open PrincipalOrders

/-- A dominant morphism of integral curves carries the generic point to the generic point. -/
theorem generic_image {D C : Curve} (f : D.scheme ⟶ C.scheme) [IsDominant f] :
    f (genericPoint D.scheme) = genericPoint C.scheme := by
  apply ((genericPoint_spec C.scheme).eq _).symm
  simpa only [Set.image_univ, denseRange_iff_closure_range.mp f.denseRange] using
    (genericPoint_spec D.scheme).image f.continuous

/-- Pullback of rational functions, obtained from the stalk morphism at the generic point. -/
def functionFieldPullback {D C : Curve} (f : D.scheme ⟶ C.scheme) [IsDominant f] :
    C.scheme.functionField →+* D.scheme.functionField :=
  (C.scheme.presheaf.stalkSpecializes (specializes_of_eq (generic_image f)) ≫
    f.stalkMap (genericPoint D.scheme)).hom

theorem functionFieldPullback_stalk {D C : Curve} (f : D.scheme ⟶ C.scheme) [IsDominant f]
    (y : D.scheme) (a : C.scheme.presheaf.stalk (f y)) :
    functionFieldPullback f (algebraMap _ C.scheme.functionField a) =
      algebraMap _ D.scheme.functionField (f.stalkMap y a) := by
  let h : genericPoint D.scheme ⤳ y := (genericPoint_spec D.scheme).specializes trivial
  let s : genericPoint C.scheme ⤳ f y := (genericPoint_spec C.scheme).specializes trivial
  let t := specializes_of_eq (generic_image f)
  change f.stalkMap _ (C.scheme.presheaf.stalkSpecializes t (C.scheme.presheaf.stalkSpecializes s a)) = _
  have ea := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (C.scheme.presheaf.stalkSpecializes_comp t s)) a
  change C.scheme.presheaf.stalkSpecializes t (C.scheme.presheaf.stalkSpecializes s a) = _ at ea
  rw [ea]
  exact LocallyRingedSpace.stalkSpecializes_stalkMap_apply f.toLRSHom _ _ h a

end
end ConjectureEGeometry.PrincipalBaseChange
