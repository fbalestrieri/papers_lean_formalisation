import ConjectureE.GeometricCohomology.Jets.RelativeCoordinates

/-! # Characters in finite affine coordinates -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable [Algebra ℂ A] {t : Fin n → A}

abbrev coords (t : Fin n → A) := Jet.Analytification.coordinates t

open MvPolynomial in
theorem coords_eval (x : A →ₐ[ℂ] ℂ) (P : Polys n) :
    eval (coords t x) P = x (aeval (R := ℂ) t P) := by
  rw [← aeval_eq_eval]
  exact (DFunLike.congr_fun (comp_aeval t x) P).symm

open MvPolynomial in
theorem coords_closed (ht : Function.Surjective (aeval (R := ℂ) t)) :
    IsClosedEmbedding (coords t) := by
  let f := aeval (R := ℂ) t
  let a := Function.surjInv ht
  let g (x : Fin n → ℂ) (b : A) := eval x (a b)
  have hc : Continuous g := continuous_pi fun b => continuous_iff_continuousAt.mpr fun x =>
    (holomorphic_eval (a b) x).continuousAt
  have he : g ∘ coords t = (fun x : A →ₐ[ℂ] ℂ => (⇑x : A → ℂ)) := by
    funext x b
    change eval (coords t x) (a b) = x b
    rw [coords_eval,Function.surjInv_eq ht b]
  refine ⟨IsEmbedding.of_comp (coordinates_continuous t) hc ?_,?_⟩
  · rw [he]
    exact IsEmbedding.induced (fun x y h => DFunLike.ext _ _ (congrFun h))
  have hr : Set.range (coords t) =
      ⋂ P : RingHom.ker f.toRingHom, {x | eval x P.val = 0} := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨y,rfl⟩ P
      change eval (coords t y) P.val = 0
      rw [coords_eval,show aeval (R := ℂ) t P.val = 0 from P.property,map_zero]
    intro h
    have hk : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval (R := ℂ) x).toRingHom := by
      intro P hP
      change aeval (R := ℂ) x P = 0
      rw [aeval_eq_eval]
      exact h ⟨P,hP⟩
    refine ⟨f.liftOfSurjective ht (aeval (R := ℂ) x) hk,funext fun i => ?_⟩
    have H := AlgHom.liftOfSurjective_apply f ht (aeval (R := ℂ) x) hk (MvPolynomial.X i)
    simp only [f,aeval_X] at H
    exact H
  rw [hr]
  exact isClosed_iInter fun P => isClosed_eq (continuous_iff_continuousAt.mpr
    fun x => (holomorphic_eval P.val x).continuousAt) continuous_const

abbrev toEuclidean (n : ℕ) : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm

def affineMap (t : Fin n → A) (x : A →ₐ[ℂ] ℂ) : EuclideanSpace ℂ (Fin n) :=
  toEuclidean n (coords t x)

theorem affine_closed (ht : Function.Surjective (MvPolynomial.aeval (R := ℂ) t)) :
    IsClosedEmbedding (affineMap t) :=
  (toEuclidean n).toHomeomorph.isClosedEmbedding.comp (coords_closed ht)

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
