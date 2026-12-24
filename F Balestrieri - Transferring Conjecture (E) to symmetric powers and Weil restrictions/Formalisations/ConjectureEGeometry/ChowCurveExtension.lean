import ConjectureEGeometry.ChowCurveImage
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Rational maps from normal curves to proper schemes

The local rings of a normal integral noetherian curve are valuation rings.
A map on the function field therefore extends over every stalk by the
valuative criterion. Spreading out these extensions and gluing the resulting
partial maps gives a morphism on the curve.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.PrincipalDegree
open PrincipalOrders
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X Y S : Scheme.{u}}

private theorem generic_spec_dominant (X : Scheme.{u}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  constructor
  apply Dense.mono (s₁ := {genericPoint X})
  · rw [Scheme.range_fromSpecStalk, Set.singleton_subset_iff]
    exact specializes_refl _
  · exact dense_iff_closure_eq.mpr (genericPoint_spec X).def

private theorem partial_generic (t : X.PartialMap Y) [IsIntegral X] (x : X) (hx : x ∈ t.domain) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      t.fromSpecStalkOfMem hx = t.fromFunctionField := by
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  apply congrArg (· ≫ t.hom)
  apply (cancel_mono t.domain.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

variable (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X] [IsProper sY]
variable (φ : Spec X.functionField ⟶ Y)
    (over : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)

private theorem full_domain_of_valuation_stalks (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    (Scheme.RationalMap.ofFunctionField sX sY φ over).domain = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  letI := hv x
  let sq : ValuativeCommSq sY := {
    R := X.presheaf.stalk x
    K := X.functionField
    i₁ := φ
    i₂ := X.fromSpecStalk x ≫ sX
    commSq := ⟨over.trans (by
      rw [← Category.assoc]
      exact congrArg (· ≫ sX) (X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)).symm)⟩ }
  have closed : UniversallyClosed sY := inferInstance
  change (@UniversallyClosed) sY at closed
  rw [UniversallyClosed.eq_valuativeCriterion] at closed
  have ex : ValuativeCriterion.Existence sY := closed.1
  obtain ⟨l, hl, hr⟩ := (ex sq).exists_lift
  let t := Scheme.PartialMap.ofFromSpecStalk sX sY l hr
  have hx : x ∈ t.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY l hr
  apply Scheme.RationalMap.mem_domain.mpr
  refine ⟨t, hx, Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, Scheme.RationalMap.fromFunctionField_ofFunctionField, ← partial_generic t x hx]
  exact (congrArg (Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ ·)
    (Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY l hr)).trans hl

include over in
/-- A map on the generic point extends over a scheme with valuation stalks
when the target is proper and separated over the indicated bases. -/
theorem exists_extension_of_valuation_stalks [S.IsSeparated] [Y.IsSeparated]
    (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    ∃ m : X ⟶ Y, X.fromSpecStalk (genericPoint X) ≫ m = φ ∧ m ≫ sY = sX := by
  let r := Scheme.RationalMap.ofFunctionField sX sY φ over
  let t := r.toPartialMap
  have htop : t.domain = ⊤ := full_domain_of_valuation_stalks sX sY φ over hv
  haveI : IsIso t.domain.ι := by rw [htop]; exact inferInstanceAs (IsIso X.topIso.hom)
  let m := inv t.domain.ι ≫ t.hom
  have e : X.fromSpecStalk (genericPoint X) ≫ m = φ := by
    have hg : genericPoint X ∈ t.domain := htop ▸ trivial
    have hr : t.fromFunctionField = φ :=
      (congrArg Scheme.RationalMap.fromFunctionField r.toRationalMap_toPartialMap).trans
        (Scheme.RationalMap.fromFunctionField_ofFunctionField sX sY φ over)
    apply Eq.trans _ hr
    change X.fromSpecStalk _ ≫ inv t.domain.ι ≫ t.hom = t.domain.fromSpecStalkOfMem _ hg ≫ t.hom
    rw [← Scheme.Opens.fromSpecStalkOfMem_ι t.domain _ hg, Category.assoc, IsIso.hom_inv_id_assoc]
  refine ⟨m, e, ?_⟩
  letI := generic_spec_dominant X
  apply ext_of_isDominant (X.fromSpecStalk (genericPoint X))
  rw [← Category.assoc, e, over]

/-- Every stalk of a normal noetherian integral curve is a valuation ring,
including the generic stalk, which is a field. -/
theorem normal_curve_stalk_valuation (C : Curve.{u})
    (normal : ∀ x : C.scheme, IsIntegrallyClosed (C.scheme.presheaf.stalk x)) (x : C.scheme) :
    ValuationRing (C.scheme.presheaf.stalk x) := by
  let R := C.scheme.presheaf.stalk x
  letI : IsIntegrallyClosed R := normal x
  letI : Ring.DimensionLEOne R := ⟨fun hp prime => prime.isMaximal_of_ne_bot hp⟩
  haveI : IsDedekindDomain R := { toIsIntegralClosure := inferInstance }
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 2 1).mp (inferInstance : IsDedekindDomain R)

end
end ConjectureEGeometry.PrincipalDegree
