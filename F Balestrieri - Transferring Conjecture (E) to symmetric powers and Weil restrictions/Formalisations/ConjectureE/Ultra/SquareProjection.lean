import ConjectureE.Ultra.TensorAuxiliary

/-! # Generic pairs of points on a plane curve -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

open scoped TensorProduct
variable [Algebra F R] [IsScalarTower F F[X] R]

/-- The projections to the two affine lines. -/
def coordinates (F R : Type) [Field F] [CommRing R] [Algebra F[X] R] [Algebra F R] :
    F[X][X] →+* R ⊗[F] R :=
  eval₂RingHom ((left F R).toRingHom.comp (base F R)) (right F R (x F R))

omit [IsScalarTower F F[X] R] in
theorem coordinates_C (P : F[X]) :
    coordinates F R (C P) = left F R (base F R P) := eval₂_C ..

omit [IsScalarTower F F[X] R] in
theorem coordinates_X :
    coordinates F R X = right F R (x F R) := eval₂_X ..

theorem coordinates_map :
    (coordinates F R).comp (mapRingHom C) = (right F R).toRingHom.comp (base F R) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · change coordinates F R ((C a).map C) = right F R (base F R (C a))
    rw [Polynomial.map_C,coordinates_C,base_C,AlgHom.commutes,AlgHom.commutes]
  · change coordinates F R ((X : F[X]).map C) = right F R (x F R)
    rw [Polynomial.map_X,coordinates_X]

include b in
theorem integral_square [Algebra F[X][X] (R ⊗[F] R)]
    (h : algebraMap F[X][X] (R ⊗[F] R) = coordinates F R) (a : R ⊗[F] R) :
    IsIntegral F[X][X] a := by
  haveI := b.finite
  have hl : (algebraMap F[X][X] (R ⊗[F] R)).comp C =
      (left F R).toRingHom.comp (base F R) := by
    rw [h]
    exact RingHom.ext fun P => coordinates_C P
  have hr : (algebraMap F[X][X] (R ⊗[F] R)).comp (mapRingHom C) =
      (right F R).toRingHom.comp (base F R) := by rw [h,coordinates_map]
  induction a using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | add a c ha hc => exact ha.add hc
  | tmul a c =>
    rw [← mul_tmul F]
    exact ((Algebra.IsIntegral.isIntegral (R := F[X]) a).map_of_comp_eq C
      (left F R).toRingHom hl).mul
      ((Algebra.IsIntegral.isIntegral (R := F[X]) c).map_of_comp_eq
        (mapRingHom C) (right F R).toRingHom hr)

include b in
theorem injective_square [IsDomain (R ⊗[F] R)] {S : Type} [CommRing S] (f : R ⊗[F] R →+* S)
    (h : Function.Injective (f.comp (coordinates F R))) : Function.Injective f := by
  letI : Algebra F[X][X] (R ⊗[F] R) := (coordinates F R).toAlgebra
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  obtain ⟨P,hP,c,he⟩ := (integral_square b rfl a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply hP
  apply h
  change f (algebraMap F[X][X] (R ⊗[F] R) P) = _
  rw [he,map_mul,ha,zero_mul,map_zero]

end Plane
end
end ConjectureE.Ultra
