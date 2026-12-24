import ConjectureE.SheafLift.SplittingLine

/-! # The étale Brauer group of the affine line in characteristic zero -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

attribute [local instance] Polynomial.algebra field_etale constants_etale smooth_line
    inverse_additive inverse_left

variable {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

theorem line_torsor (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] : Torsor (overTop k[X] K[X]) (onLine (k := k) (K := K)) := by
  haveI : Surjective (overTop k[X] K[X]).left :=
    ⟨(RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
      (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat k[X] K[X]))).2⟩
  apply torsor_of_action (Family.lineBase k) _ (polyAction (k := k) (K := K))
    _ _ (fun _ => (Brauer.terminalTest _).hom_ext _ _)
  · intro g h e
    apply AlgEquiv.ext
    intro x
    have hh := DFunLike.congr_fun e (C x)
    change (C x).map g.toRingEquiv.toRingHom = (C x).map h.toRingEquiv.toRingHom at hh
    rw [map_C,map_C] at hh
    exact C_injective hh
  · intro D _ _ _ _ a b _
    letI : Algebra k D := Algebra.compHom D (algebraMap k k[X])
    haveI : IsScalarTower k k[X] D := IsScalarTower.of_algebraMap_eq' rfl
    let F := FractionRing D
    let fieldMap (a : K[X] →ₐ[k[X]] D) : K →ₐ[k] F :=
      (incl k D F).comp ((a.restrictScalars k).comp (incl k K K[X]))
    obtain ⟨g,hg⟩ := normal_embeddings (fieldMap a) (fieldMap b)
    refine ⟨g,?_⟩
    apply AlgHom.ext
    have e : (a.comp (polyAction g)).toRingHom = b.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro x
        change a ((C x).map g.toRingEquiv.toRingHom) = b (C x)
        rw [map_C]
        exact IsFractionRing.injective D F (hg x)
      · have ha : a X = algebraMap k[X] D X := by
          simpa only [show algebraMap k[X] K[X] X = X from map_X (algebraMap k K)] using a.commutes X
        have hb : b X = algebraMap k[X] D X := by
          simpa only [show algebraMap k[X] K[X] X = X from map_X (algebraMap k K)] using b.commutes X
        change a (X.map g.toRingEquiv.toRingHom) = b X
        rw [map_X,ha,hb]
    exact fun x => DFunLike.congr_fun e x
  · exact AlgHom.ext fun _ => Polynomial.map_id
  · exact fun g h => arrow_injective ((action_mul g h).trans (arrow_comp _ _))

abbrev retraction (k : Type) [Field k] : k[X] →+* k[X] := C.comp (evalRingHom 0)

theorem retract_map {L : Type} [Field L] (g : k →+* L) :
    (retraction L).comp (mapRingHom g) = (mapRingHom g).comp (retraction k) := by
  apply RingHom.ext
  intro p
  change C (eval 0 (p.map g)) = (C (eval 0 p)).map g
  rw [eval_zero_map,map_C]

theorem retract_over (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] :
    spec (retraction K) ≫ (test k[X] K[X]).hom =
      (test k[X] K[X]).hom ≫ spec (retraction k) := by
  change _ ≫ spec (mapRingHom (algebraMap k K)) = spec (mapRingHom (algebraMap k K)) ≫ _
  rw [spec_comp,spec_comp,retract_map]

theorem retract_commutes (g : K ≃ₐ[k] K) :
    spec (retraction K) ≫ (onLine g).left = (onLine g).left ≫ spec (retraction K) := by
  change _ ≫ spec (mapRingHom g.toRingEquiv.toRingHom) = spec (mapRingHom g.toRingEquiv.toRingHom) ≫ _
  rw [spec_comp,spec_comp,retract_map]

theorem retracts [CharZero k] (a : lineClass k) :
    cohomologicalPullback (spec (retraction k)) 2 (classOf.{0} a) = classOf.{0} a := by
  obtain ⟨K,_,_,_,_,h⟩ := splits_line k a
  obtain ⟨c,hc⟩ := has_defect_of_lift (r := onLine (k := k) (K := K)) action_mul
    (fun g => res_value a (onLine g)) h (pid_lift k[X] K[X])
  have he (z : Sec (gm k[X]) (test k[X] K[X])) :
      pull (spec (retraction k)) (inverseImageUnits _) (spec (retraction K))
        (retract_over k K) z = z := by
    obtain ⟨x,rfl⟩ := (unit_bijective k[X] K[X]).surjective z
    rw [pull_unit]
    apply congrArg (unit k[X] K[X])
    apply Units.ext
    change C (eval 0 x.val) = x.val
    obtain ⟨t,_,ht⟩ := Polynomial.isUnit_iff.mp x.isUnit
    rw [← ht,eval_C]
  rw [pull_class]
  symm
  apply (line_torsor k K).compare hc
  have H := hc.atPoint (spec (retraction k)) (inverseImageUnits _) (V := test k[X] K[X])
    (spec (retraction K)) (retract_over k K) onLine (fun g => retract_commutes g)
  simp_rw [he] at H
  exact H

theorem affine_line_brauer (k : Type) [Field k] [CharZero k] :
    Brauer.Br₀ (Family.lineBase k) = ⊤ := by
  apply (Brauer.constant_iff_surjective _).mpr
  intro b
  refine ⟨brauerPullback (Family.atMap (0 : k)) b,?_⟩
  rw [← AddMonoidHom.comp_apply,← brauerPullback_comp]
  change brauerPullback (spec C ≫ spec (evalRingHom (0 : k))) b = b
  rw [spec_comp]
  apply Subtype.ext
  change cohomologicalPullback (spec (retraction k)) 2 b.val = b.val
  obtain ⟨a,ha⟩ := represented b.val
  rw [← ha]
  exact retracts a

end
end ConjectureE.SheafLift
