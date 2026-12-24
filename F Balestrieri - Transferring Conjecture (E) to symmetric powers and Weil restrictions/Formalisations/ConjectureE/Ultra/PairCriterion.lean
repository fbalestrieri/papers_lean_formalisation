import ConjectureE.Ultra.PairEstimate

/-! # The coincidence ideal of two algebra maps from a plane curve -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

open scoped TensorProduct
variable {S : Type} [CommRing S] [Algebra F R] [IsScalarTower F F[X] R]
    [IsDomain R] [CharZero F] [IsDomain (R ⊗[F] R)]

theorem coincidence (f g : R →+* S) (e : f.comp (algebraMap F R) = g.comp (algebraMap F R))
    (inj : Function.Injective (eval₂RingHom (f.comp (base F R)) (g (x F R))))
    (small : Small b f g) {w : R} (hw : w ≠ 0) :
    f w ∉ Ideal.span {f (x F R) - g (x F R), g b.gen - f b.gen} := by
  letI : Algebra F S := (f.comp (algebraMap F R)).toAlgebra
  let u : R →ₐ[F] S := ⟨f,fun _ => rfl⟩
  let v : R →ₐ[F] S := ⟨g,fun a => DFunLike.congr_fun e.symm a⟩
  let π := (Algebra.TensorProduct.lift u v (fun _ _ => Commute.all ..)).toRingHom
  have hu : π.comp (left F R).toRingHom = f :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft u v (fun _ _ => Commute.all ..))
  have hv : π.comp (right F R).toRingHom = g :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight u v (fun _ _ => Commute.all ..))
  have l (a) : π (left F R a) = f a := DFunLike.congr_fun hu a
  have r (a) : π (right F R a) = g a := DFunLike.congr_fun hv a
  have eq : π.comp (coordinates F R) = eval₂RingHom (f.comp (base F R)) (g (x F R)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · rw [RingHom.comp_apply,coordinates_C,l]
      symm
      exact eval₂_C ..
    rw [RingHom.comp_apply,coordinates_X,r]
    symm
    exact eval₂_X ..
  have h := avoids b π (by rw [eq]; exact inj) (by rw [hu,hv]; exact small) hw
  simpa only [gap,map_sub,l,r] using h

end Plane
end
end ConjectureE.Ultra
