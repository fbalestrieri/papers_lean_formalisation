import ConjectureE.CurveMap.PlanePointDivision

/-! # Base change of an étale plane chart -/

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
    (u : U ⟶ Spec (.of S)) (r : R →+* k)

attribute [local instance] Polynomial.algebra

theorem horizontal_square :
    IsPullback (lineBase k) (spec (Polynomial.mapRingHom r))
      (spec r) (spec (Polynomial.C (R := R))) := by
  letI : Algebra R k := r.toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R k R[X] k[X])

theorem horizontal_exists [Etale (u ≫ spec (algebraMap R[X] S))] :
    ∃ q, Horizontal u r q ∧ Etale q := by
  let l := u ≫ spec (algebraMap R[X] S)
  have he : l ≫ spec (Polynomial.C (R := R)) = u ≫ spec (scalar S (R := R)) := by
    rw [show l = _ from rfl,Category.assoc,spec_comp]
  have hc : snd u r ≫ spec r = (fst u r ≫ l) ≫ spec (Polynomial.C (R := R)) := by
    rw [Category.assoc,he]
    exact pullback.condition.symm
  let h := horizontal_square r
  let q := h.lift (snd u r) (fst u r ≫ l) hc
  have h1 : q ≫ lineBase k = snd u r := h.lift_fst ..
  have h2 : q ≫ spec (Polynomial.mapRingHom r) = fst u r ≫ l := h.lift_snd ..
  refine ⟨q,⟨h1,h2⟩,?_⟩
  have sq : IsPullback q (fst u r) (spec (Polynomial.mapRingHom r)) l := by
    apply IsPullback.of_right _ h2 h
    rw [h1,he]
    exact (IsPullback.of_hasPullback _ _).flip
  exact MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance

theorem fibre_affine [IsAffine U] : IsAffine (fibre u r) := by
  haveI : IsAffineHom (u ≫ spec (scalar S (R := R))) := isAffineHom_of_isAffine _
  exact isAffine_of_isAffineHom (snd u r)

theorem marked_lift (a : Mark R S) (x : Spec (.of R) ⟶ U) (hx : x ≫ u = spec a.ev) :
    ∃ y : RationalPoint (snd u r), Marked u r a y ∧ y.val ≫ fst u r = spec r ≫ x := by
  have he : (spec r ≫ x) ≫ u ≫ spec (scalar S (R := R)) = 𝟙 _ ≫ spec r := by
    rw [Category.assoc,← Category.assoc x,hx,spec_comp,a.comm,Category.id_comp]
    change _ ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id,Category.comp_id]
  refine ⟨⟨pullback.lift _ _ he,pullback.lift_snd ..⟩,?_,pullback.lift_fst ..⟩
  change pullback.lift _ _ he ≫ pullback.fst _ _ ≫ u = _
  rw [pullback.lift_fst_assoc,Category.assoc,hx,spec_comp]

end Plane

end
end ConjectureE.CurveMap
