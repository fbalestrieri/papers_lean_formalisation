import ConjectureE.Implicit.LocalDivision
import ConjectureE.CurveMap.NearAgreement
import ConjectureE.Implicit.StandardDifferences
import ConjectureE.CurveMap.StandardLine

/-! # Agreement after restricting a smooth chart to a coordinate line -/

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

variable {B A R F : Type} [CommRing B] [CommRing A] [CommRing R] [CommRing F] [IsLocalRing F]
    [Algebra B A] {X : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (m : ℕ)
    (j : space A ⟶ X) [Mono j] (i : k →+* B)
    (hj : j ≫ p = spec (algebraMap B A) ≫ spec i)
    (s : k →+* R)

section Restrict
variable [Algebra B R[X]] (P : StandardEtalePresentation B A)
    (hs : (algebraMap B R[X]).comp i = C.comp s)
    (ht : ∃ z, algebraMap B R[X] z = Polynomial.X)

include hs hj in
omit [Mono j] [IsProper p] in
theorem restricted_base :
    (spec (right B A R) ≫ j) ≫ p =
      (spec (openMap (restricted P R)) ≫
        spec (scalar (AdjoinRoot (restricted P R).f) (R := R))) ≫ spec s := by
  have sq := tensor_square (B := B) (A := A) (R := R)
  have he : spec (openMap (restricted P R)) ≫
      spec (scalar (AdjoinRoot (restricted P R).f) (R := R)) =
        spec (left B A R) ≫ spec C := by
    unfold Implicit.Deformation.scalar Ultra.Plane.base
    rw [spec_comp,← RingHom.comp_assoc,openMap_base,spec_comp]
  rw [he,Category.assoc,hj,← Category.assoc,← sq.w,Category.assoc,Category.assoc,
    spec_comp,spec_comp,hs,spec_comp,spec_comp]

include hs hj ht in
omit [IsProper p] in
theorem restricted_mono :
    Mono (pullback.lift _ _ (restricted_base p j i hj s P hs)) := by
  constructor
  intro T x y e
  have h₁ := congrArg (· ≫ pullback.fst p (spec s)) e
  have h₂ := congrArg (· ≫ pullback.snd p (spec s)) e
  simp only [Category.assoc,pullback.lift_fst,pullback.lift_snd] at h₁ h₂
  apply tensor_ext ht
  · exact (cancel_mono j).mp (by rwa [Category.assoc,Category.assoc])
  unfold Implicit.Deformation.scalar Ultra.Plane.base at h₂
  rw [spec_comp,← RingHom.comp_assoc,openMap_base,← spec_comp] at h₂
  exact h₂

variable [CharZero k] [CharZero (IsLocalRing.ResidueField F)] (a c : A →+* R) (t v : R)
    (ha : a.comp (algebraMap B A) = (evalRingHom t).comp (algebraMap B R[X]))
    (hc : c.comp (algebraMap B A) = (evalRingHom v).comp (algebraMap B R[X]))
    (e : R →+* F) (hv : e t = e v)

include hs hj ht ha hc hv in
theorem restricted_near
    (D : Difference (P.f.map (algebraMap B R[X])) t (a P.x))
    (E : Difference (P.f.map (algebraMap B R[X])) v (c P.x))
    (hu : IsUnit (value v (c P.x) D.G)) :
    Near p (m+1) (spec e) (spec a ≫ j) (spec c ≫ j) := by
  let Q := restricted P R
  let u := spec (openMap Q)
  haveI : IsOpenImmersion u := openMap_open Q
  haveI := openMap_etale Q
  let L := movement Q.monic_f D E hu
  haveI : Nontrivial (AdjoinRoot Q.f) := (e.comp L.a.ev).domain_nontrivial
  have hl : e L.w = 0 := movement_zero Q.monic_f D E hu e hv
  obtain ⟨sol,d,hd⟩ := local_division _ m e L hl
  obtain ⟨x,hx,ex⟩ := tensor_mark P a t ha D
  obtain ⟨y,hy,ey⟩ := tensor_mark P c v hc E
  have H := agreement p (spec s) u (spec (right B A R) ≫ j) (restricted_base p j i hj s P hs)
    (restricted_mono p j i hj s P hs ht) sol x y hx hy
  rw [← Category.assoc x,ex,← Category.assoc y,ey] at H
  refine ⟨_,spec sol.structureMap,(HasRingHomProperty.Spec_iff (P := @Etale)).mpr sol.A.etale,
    H,spec d,?_⟩
  rw [spec_comp,hd]

end Restrict

variable [CharZero k] [CharZero (IsLocalRing.ResidueField F)] (P : StandardEtalePresentation B A)
    (φ : B →+* R[X]) (hs : φ.comp i = C.comp s) (ht : ∃ z, φ z = Polynomial.X)
    (a c : A →+* R) (t v : R)
    (ha : a.comp (algebraMap B A) = (evalRingHom t).comp φ)
    (hc : c.comp (algebraMap B A) = (evalRingHom v).comp φ)
    (e : R →+* F) (he : e.comp a = e.comp c) (hv : e t = e v)

include hj P hs ht ha hc he hv in
theorem line_near :
    Near p (m+1) (spec e) (spec a ≫ j) (spec c ≫ j) := by
  let r := IsLocalRing.residue F
  obtain ⟨d,hdr,D,E,hu⟩ := PlaneRoot.shrink P φ a t ha (r.comp e) c v hc
    (by rw [RingHom.comp_assoc,RingHom.comp_assoc,he]) (by simp only [RingHom.comp_apply,hv])
  have hd : IsUnit (e d) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hdr
  let T := Localization.Away d
  let l := algebraMap R T
  haveI : IsOpenImmersion (spec l) := IsOpenImmersion.of_isLocalization d
  let f : T →+* F := IsLocalization.Away.lift d hd
  have hf : f.comp l = e := RingHom.ext (fun x => IsLocalization.Away.lift_eq d hd x)
  apply Near.descend (spec l) (spec f) (by rw [spec_comp,hf])
  rw [← Category.assoc,← Category.assoc (spec l) (spec c),spec_comp,spec_comp]
  letI : Algebra B T[X] := (change φ l).toAlgebra
  have hs' : (change φ l).comp i = C.comp (l.comp s) := by
    rw [change,RingHom.comp_assoc,hs]
    exact RingHom.ext (fun z => Polynomial.map_C _)
  have ht' : ∃ z, change φ l z = Polynomial.X := by
    obtain ⟨z,hz⟩ := ht
    exact ⟨z,by rw [change,RingHom.comp_apply,hz]; exact Polynomial.map_X _⟩
  have hv' : f (l t) = f (l v) := by rw [← RingHom.comp_apply,← RingHom.comp_apply,hf,hv]
  exact restricted_near p m j i hj (l.comp s) P hs' ht' (l.comp a) (l.comp c) (l t) (l v)
    (change_point φ a t ha l) (change_point φ c v hc l) f hv' D E hu

end Plane

end
end ConjectureE.CurveMap
