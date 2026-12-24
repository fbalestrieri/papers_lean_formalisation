import ConjectureE.CurveMap.PlaneBaseChange
import ConjectureE.Implicit.MonicMovement

/-! # Standard étale algebras as opens of monogenic algebras -/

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
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A] (P : StandardEtalePresentation B A)

def openMap : AdjoinRoot P.f →+* A :=
  ((P.equivRing.trans P.P.equivAwayAdjoinRoot).symm.toRingEquiv.toRingHom).comp
    (algebraMap (AdjoinRoot P.f) _)

theorem openMap_base :
    (openMap P).comp (algebraMap B (AdjoinRoot P.f)) = algebraMap B A := by
  apply RingHom.ext
  intro b
  rw [openMap,RingHom.comp_assoc,← IsScalarTower.algebraMap_eq]
  exact (P.equivRing.trans P.P.equivAwayAdjoinRoot).symm.commutes b

theorem openMap_root : openMap P (AdjoinRoot.root P.f) = P.x := by
  let e := P.equivRing.trans P.P.equivAwayAdjoinRoot
  apply e.injective
  change e (e.symm _) = P.P.equivAwayAdjoinRoot (P.equivRing P.x)
  rw [AlgEquiv.apply_symm_apply,P.equivRing_x]
  simp [StandardEtalePair.equivAwayAdjoinRoot]

theorem openMap_open : IsOpenImmersion (spec (openMap P)) := by
  let e := (P.equivRing.trans P.P.equivAwayAdjoinRoot).symm.toRingEquiv.toCommRingCatIso
  let d := AdjoinRoot.mk P.f P.g
  haveI := IsOpenImmersion.of_isLocalization (S := Localization.Away d) d
  rw [openMap,← spec_comp]
  change IsOpenImmersion (Spec.map e.hom ≫ _)
  infer_instance

theorem openMap_etale :
    Etale (spec (openMap P) ≫ spec (algebraMap B (AdjoinRoot P.f))) := by
  rw [spec_comp,openMap_base]
  haveI : Algebra.IsStandardEtale B A := ⟨⟨P⟩⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

variable {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R[X] T]
    (Q : StandardEtalePresentation R[X] T) (y : T →+* R)
    {t s : R} (h : y.comp (algebraMap R[X] T) = evalRingHom t) (e : y Q.x = s)

include h e in
theorem openMap_mark (D : Difference Q.f t s) :
    spec y ≫ spec (openMap Q) = spec D.mark.ev := by
  rw [spec_comp]
  apply congrArg spec
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [D.mark_mk,← AdjoinRoot.aeval_eq,aeval_def,hom_eval₂,RingHom.comp_apply,
    openMap_root,RingHom.comp_assoc,openMap_base,h,e]
  rfl

end Plane

end
end ConjectureE.CurveMap
