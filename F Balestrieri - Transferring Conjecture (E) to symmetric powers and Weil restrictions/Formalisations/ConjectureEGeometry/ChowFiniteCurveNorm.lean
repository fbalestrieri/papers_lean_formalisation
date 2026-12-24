import ConjectureEGeometry.ChowFiniteNormPrimes
import ConjectureEGeometry.ChowCurveAffineOrders

/-! # Proper pushforward and norms of rational functions

For a finite surjection of integral curves over a characteristic-zero field,
the pushforward of a principal divisor is the principal divisor of the
function-field norm. The statement includes nonnormal proper curves.
-/

open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.ChowFiniteOrder
open ZeroCycles PrincipalOrders Chow PrincipalBaseChange
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

variable {C D : Curve.{u}} (g : C.scheme ⟶ D.scheme) [IsFinite g] [Surjective g]
local notation "K" => D.scheme.functionField
local notation "F" => C.scheme.functionField

/-- The extension of function fields induced by the map of generic stalks. -/
abbrev curveFieldAlgebra : Algebra K F := (functionFieldPullback g).toAlgebra

/-- The quasi-finiteness of the generic stalk proves that this extension is finite. -/
theorem curveField_finite : letI := curveFieldAlgebra g; FiniteDimensional K F := by
  letI := curveFieldAlgebra g
  haveI : Algebra.QuasiFinite K F := by
    change (functionFieldPullback g).QuasiFinite
    let η := genericPoint C.scheme
    let e := D.scheme.presheaf.stalkSpecializes (specializes_of_eq (generic_image g))
    have iso {x y : D.scheme} (h : x = y) : IsIso (D.scheme.presheaf.stalkSpecializes (specializes_of_eq h)) := by
      subst y
      rw [D.scheme.presheaf.stalkSpecializes_refl]
      infer_instance
    haveI : IsIso e := iso (generic_image g)
    exact (show (g.stalkMap η).hom.QuasiFinite from g.quasiFiniteAt η).comp
      (RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _ (asIso e).commRingCatIsoToRingEquiv.surjective))
  exact Module.Finite.of_quasiFinite

omit [IsFinite g] in
/-- Rational-function pullback agrees with pullback of a section on every
pair of corresponding nonempty affine opens. -/
theorem functionFieldPullback_section (U : D.scheme.Opens) [Nonempty U] [Nonempty (g ⁻¹ᵁ U)]
    (a : Γ(D.scheme,U)) :
    functionFieldPullback g (algebraMap _ K a) = algebraMap _ F (g.app U a) := by
  obtain ⟨x⟩ := ‹Nonempty (g ⁻¹ᵁ U)›
  let y : U := ⟨g x.val,x.property⟩
  letI := TopCat.Presheaf.algebra_section_stalk D.scheme.presheaf y
  letI := TopCat.Presheaf.algebra_section_stalk C.scheme.presheaf x
  haveI := functionField_isScalarTower D.scheme U y
  haveI := functionField_isScalarTower C.scheme (g ⁻¹ᵁ U) x
  rw [IsScalarTower.algebraMap_apply _ (D.scheme.presheaf.stalk y.val) K,
    IsScalarTower.algebraMap_apply _ (C.scheme.presheaf.stalk x.val) F,
    functionFieldPullback_stalk g x.val]
  exact congrArg (algebraMap _ F) (g.germ_stalkMap_apply U x.val x.property a)

/-- The proper cycle pushforward equals the divisor of the actual field norm. -/
theorem finite_curve_push_principal {k : Type u} [Field k] [CharZero k]
    (p : D.scheme ⟶ Spec (.of k)) [LocallyOfFiniteType p] (f : Fˣ) :
    letI := curveFieldAlgebra g
    pushforward g (principalDivisor C f) = principalDivisor D (Units.map (Algebra.norm K) f) := by
  letI := curveFieldAlgebra g
  haveI := curveField_finite g
  haveI : JacobsonSpace C.scheme := LocallyOfFiniteType.jacobsonSpace (g ≫ p)
  apply (FreeAbelianGroup.equivFinsupp _).injective
  ext y
  change FreeAbelianGroup.coeff y (pushforward g _) = FreeAbelianGroup.coeff y (principalDivisor _ _)
  erw [principalDivisor_coeff D _ y]
  obtain ⟨U, aff, hy, _⟩ := exists_isAffineOpen_mem_and_subset (show y.val ∈ (⊤ : D.scheme.Opens) from trivial)
  let yt : U := ⟨y.val,hy⟩
  letI : Nonempty U := ⟨yt⟩
  let V := g ⁻¹ᵁ U
  haveI : Nonempty V := by
    obtain ⟨x,hx⟩ := g.surjective y.val
    exact ⟨⟨x,show g x ∈ U from hx ▸ hy⟩⟩
  let A := Γ(D.scheme,U)
  let B := Γ(C.scheme,V)
  let P := chartPrime U aff y hy
  letI : Algebra A B := curveChartAlgebra g U
  haveI : Module.Finite A B := g.finite_app U aff
  letI : Algebra A (D.scheme.presheaf.stalk y.val) := TopCat.Presheaf.algebra_section_stalk D.scheme.presheaf yt
  haveI := aff.isLocalization_stalk yt
  haveI := functionField_isScalarTower D.scheme U yt
  haveI : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen D.scheme U aff
  haveI : IsFractionRing B F := functionField_isFractionRing_of_isAffineOpen C.scheme V (aff.preimage g)
  haveI : P.IsMaximal := aff.primeIdealOf_isMaximal_of_isClosed yt y.property
  letI : Fintype (P.primesOver B) := chartPrimesFintype g U aff y hy
  letI : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A K F := IsScalarTower.of_algebraMap_eq fun a => (functionFieldPullback_section g U a).symm
  obtain ⟨a,b,hb,rep⟩ := IsFractionRing.div_surjective B f.val
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha : a ≠ 0 := by intro h; rw [h,map_zero,zero_div] at rep; exact f.ne_zero rep.symm
  exact (coeff_push_principal_on_affine C D g U aff y hy f a b ha hb' rep.symm).trans
    (curve_norm_order_eq_primeSum D p y.val P f a b ha hb' rep.symm).symm

end
end ConjectureEGeometry.ChowFiniteOrder
