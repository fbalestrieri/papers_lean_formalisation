import ConjectureE.SheafLift.FibrationKummer
import ConjectureE.ProjectiveSpace.PolynomialCharts
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Picard and Brauer groups on polynomial charts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open scoped Polynomial
open Family
attribute [local instance] Polynomial.algebra

def Vanish (X : Scheme.{0}) : Prop :=
  (∀ a : Pic.H X, a = 0) ∧ ∀ b : Brauer.Br X, b = 0

theorem Vanish.of_retract (h : Vanish Y) (f : X ⟶ Y) (s : Y ⟶ X) (e : f ≫ s = 𝟙 _) :
    Vanish X := by
  constructor
  · intro a
    have H := cohomologicalPullback_comp f s 1 a
    rwa [e,cohomologicalPullback_id,h.1 (cohomologicalPullback s 1 a),map_zero] at H
  intro b
  have H := congrArg (fun m => m b) (brauerPullback_section s f e)
  change brauerPullback f (brauerPullback s b) = b at H
  rw [h.2 (brauerPullback s b),map_zero] at H
  exact H.symm

theorem Vanish.of_equiv {R S : Type} [CommRing R] [CommRing S]
    (h : Vanish (space S)) (e : R ≃+* S) : Vanish (space R) := by
  apply h.of_retract (spec e.symm.toRingHom) (spec e.toRingHom)
  rw [spec_comp,show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ by
    exact RingHom.ext fun x => e.symm_apply_apply x]
  exact Spec.map_id _

theorem field_vanish (K : Type) [Field K] [IsAlgClosed K] : Vanish (space K) := by
  refine ⟨?_,Brauer.fieldBr_zero K⟩
  haveI : Subsingleton (Pic.H (space K)) := first_zero_of_lift (by
    intro z
    obtain ⟨x,hx⟩ := pid_lift K K (res _ (overTop K K) z)
    refine ⟨res _ (fromTop K) x,?_⟩
    have he : fromTop K ≫ overTop K K = 𝟙 _ := (Brauer.terminalTest _).hom_ext _ _
    rw [natural,hx,res_comp,he,res_id])
  exact fun a => Subsingleton.elim ..

variable [CharZero k]

theorem polynomial_vanish (R : Type) [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.Smooth k R] (h : Vanish (space R)) : Vanish (space R[X]) := by
  let p := spec (algebraMap k R)
  haveI : IsIntegral (space R) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap k R))).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have sq : IsPullback (parameter k R[X]) (spec (algebraMap R R[X])) (lineBase k) p :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout k R k[X] R[X])).flip
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := Pic.line_picard sq a
    rw [h.1 b,map_zero]
  · intro a
    obtain ⟨b,rfl⟩ := relative_line_brauer p sq a
    rw [h.2 b,map_zero]

variable [IsAlgClosed k]

theorem finite_vanish (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (m : ℕ) :
    Vanish (space (MvPolynomial (Fin m) k)) := by
  induction m with
  | zero => exact (field_vanish k).of_equiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv
  | succ n ih =>
    haveI : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
    exact (polynomial_vanish (k := k) _ ih).of_equiv (MvPolynomial.finSuccEquiv k n).toRingEquiv

theorem affine_vanish (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (ι : Type) [Finite ι] :
    Vanish (space (MvPolynomial ι k)) := by
  letI := Fintype.ofFinite ι
  exact (finite_vanish k _).of_equiv
    (MvPolynomial.renameEquiv k (Fintype.equivFin ι)).toRingEquiv

theorem projective_brauer (b : Brauer.Br (Proj (projGrading k d))) : b = 0 := by
  haveI := projectiveSpace_integral k d
  haveI := ProjectiveSpace.smooth k d
  apply open_brauer_injective (projectiveStructure k d) (polynomialChart (0 : Fin (d+1)) k)
  rw [map_zero]
  exact (affine_vanish k _).2 _

end
end ConjectureE.SheafLift.Projective
