import ConjectureE.CurveMap.OpenMonogenic
import ConjectureE.SheafLift.UniversalRoot

/-! # A coordinate line in a standard étale chart -/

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

open SheafLift

open Polynomial Implicit.Deformation.PlaneRoot

open scoped TensorProduct
open SheafLift.KummerChart
variable {B A R : Type} [CommRing B] [CommRing A] [CommRing R]
    [Algebra B A] [Algebra B R[X]]

abbrev right (B A R : Type) [CommRing B] [CommRing A] [CommRing R]
    [Algebra B A] [Algebra B R[X]] :=
  (Algebra.TensorProduct.includeRight : A →ₐ[B] R[X] ⊗[B] A).toRingHom

abbrev left (B A R : Type) [CommRing B] [CommRing A] [CommRing R]
    [Algebra B A] [Algebra B R[X]] :=
  algebraMap R[X] (R[X] ⊗[B] A)

theorem tensor_square :
    IsPullback (spec (left B A R)) (spec (right B A R))
      (spec (algebraMap B R[X])) (spec (algebraMap B A)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B R[X] A)

omit [Algebra B A] in
theorem line_ext (h : ∃ z, algebraMap B R[X] z = X) (x y : U ⟶ Spec (.of R[X]))
    (hc : x ≫ spec C = y ≫ spec C)
    (ht : x ≫ spec (algebraMap B R[X]) = y ≫ spec (algebraMap B R[X])) : x = y := by
  obtain ⟨z,hz⟩ := h
  have he := congrArg coord hc
  have he' := congrArg coord ht
  rw [spec,coord_nat,coord_nat] at he he'
  apply ext_to_Spec
  change coord x = coord y
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he)
  rw [← hz]
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he') z

theorem tensor_ext (h : ∃ z, algebraMap B R[X] z = X)
    (x y : U ⟶ Spec (.of (R[X] ⊗[B] A)))
    (ha : x ≫ spec (right B A R) = y ≫ spec (right B A R))
    (hr : x ≫ spec (left B A R) ≫ spec C = y ≫ spec (left B A R) ≫ spec C) :
    x = y := by
  have sq := tensor_square (B := B) (A := A) (R := R)
  apply sq.hom_ext _ ha
  apply line_ext h
  · rwa [Category.assoc,Category.assoc]
  rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,← Category.assoc y,ha]

variable (P : StandardEtalePresentation B A)

abbrev restricted (P : StandardEtalePresentation B A) (R : Type) [CommRing R] [Algebra B R[X]] :=
  StandardEtalePresentation.baseChange (T := R[X]) P

theorem tensor_mark (a : A →+* R) (t : R)
    (ha : a.comp (algebraMap B A) = (evalRingHom t).comp (algebraMap B R[X]))
    (D : Difference (P.f.map (algebraMap B R[X])) t (a P.x)) :
    ∃ z : Spec (.of R) ⟶ Spec (.of (R[X] ⊗[B] A)),
      z ≫ spec (openMap (restricted P R)) = spec D.mark.ev ∧
      z ≫ spec (right B A R) = spec a := by
  have h : spec (evalRingHom t) ≫ spec (algebraMap B R[X]) = spec a ≫ spec (algebraMap B A) := by
    rw [spec_comp,spec_comp,ha]
  let sq := tensor_square (B := B) (A := A) (R := R)
  let z := sq.lift _ _ h
  have hz : z ≫ spec (right B A R) = spec a := sq.lift_snd ..
  refine ⟨z,?_,hz⟩
  let y := (Spec.preimage z).hom
  have hy : spec y = z := Spec.map_preimage _
  have h1 : y.comp (left B A R) = evalRingHom t := by
    suffices he : spec (y.comp (left B A R)) = spec (evalRingHom t) from
      CommRingCat.hom_ext_iff.mp (Spec.map_injective he)
    rw [← spec_comp,hy]
    exact sq.lift_fst ..
  have h2 : y.comp (right B A R) = a := by
    suffices he : spec (y.comp (right B A R)) = spec a from
      CommRingCat.hom_ext_iff.mp (Spec.map_injective he)
    rw [← spec_comp,hy,hz]
  rw [← hy]
  exact openMap_mark (restricted P R) y h1 (DFunLike.congr_fun h2 P.x) D

end Plane

end
end ConjectureE.CurveMap
