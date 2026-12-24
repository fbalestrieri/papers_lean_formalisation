import ConjectureE.CurveMap.ComponentDivisor
import ConjectureE.SheafLift.GenericSplitting

/-! # Division of the difference of two points on a plane chart -/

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

theorem pointed_component [CharZero k] [IsAffine U] (q : U ⟶ Family.line k) [Etale q]
    (x : Spec (.of k) ⟶ U) :
    ∃ (C : Curve.{0}) (v : C.scheme ⟶ U), IsAffine C.scheme ∧
      IsOpenImmersion v ∧ IsClosedImmersion v ∧ ∃ c : Spec (.of k) ⟶ C.scheme, c ≫ v = x := by
  haveI := SheafLift.smooth_line k
  haveI : IsAffineHom (q ≫ lineBase k) := isAffineHom_of_isAffine _
  obtain ⟨O,ho,hi,hc⟩ := EtaleScheme.integral_neighbourhood (q ≫ lineBase k) x
  haveI : IsAffine O.toScheme := isAffine_of_isAffineHom O.ι
  haveI := LocallyOfFiniteType.isLocallyNoetherian (O.ι ≫ q ≫ lineBase k)
  haveI : IsNoetherian O.toScheme := ⟨⟩
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toCommRingCatIso
  have hd := SmoothDimension.etale_dimension (O.ι ≫ q ≫ Spec.map e.hom)
  let C : Curve := ⟨O.toScheme,by simpa using hd⟩
  exact ⟨C,O.ι,inferInstance,inferInstance,hc,_,IsOpenImmersion.lift_fac O.ι x ho⟩

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S]
    {b : PowerBasis R[X] S} {P : Movement b} {m : ℕ}
    {F : Type} [Field F] {a : R →+* F} (E : Division b P m a)
    (f : E.A.B →+* k) (u : U ⟶ Spec (.of S)) [IsOpenImmersion u]

theorem same_mark {r : R →+* k} (x y : RationalPoint (snd u r)) (a c : Mark R S)
    (hx : Marked u r a x) (hy : Marked u r c y) (he : r.comp c.ev = r.comp a.ev) : x = y := by
  apply Subtype.ext
  apply pullback.hom_ext
  · apply (cancel_mono u).mp
    unfold Marked at hx hy
    rw [Category.assoc,Category.assoc,hx,hy,he]
  exact x.property.trans y.property.symm

/-- The pointed étale solution gives actual division in the Chow group
after every field specialisation of the parameters. -/
theorem specialized [CharZero k] [Nontrivial S] [IsAffine (fibre u (f.comp E.structureMap))]
    (q : fibre u (f.comp E.structureMap) ⟶ Family.line k) [Etale q] (h : Horizontal u (f.comp E.structureMap) q)
    (p : Y ⟶ Spec (.of k)) [IsProper p] (g : fibre u (f.comp E.structureMap) ⟶ Y)
    [LocallyOfFiniteType g] [IsSeparated g] [LocallyQuasiFinite g] (hg : g ≫ p = snd u (f.comp E.structureMap))
    (x y : RationalPoint (snd u (f.comp E.structureMap))) (hx : Marked u (f.comp E.structureMap) P.a x) (hy : Marked u (f.comp E.structureMap) P.c y) :
    ∃ c, RationalPoint.cls p (RationalPoint.image (snd u (f.comp E.structureMap)) p g hg x) -
      RationalPoint.cls p (RationalPoint.image (snd u (f.comp E.structureMap)) p g hg y) = (m+1) • c := by
  by_cases hu : (f.comp E.structureMap) P.w = 0
  · have he := same_mark u x y _ _ hx hy (P.none (f.comp E.structureMap) hu)
    exact ⟨0,by rw [he,sub_self,smul_zero]⟩
  obtain ⟨C,v,_,_,_,b,hb⟩ := pointed_component q x.val
  obtain ⟨D,j,d,_,_,e,normal⟩ := complete_normal C (v ≫ q) p (v ≫ g)
  have hp : j ≫ d ≫ p = v ≫ snd u (f.comp E.structureMap) := by rw [← Category.assoc,e,Category.assoc,hg]
  obtain ⟨z,hz⟩ := component_divisor E f u h v j (d ≫ p) hp normal hu x y hx hy
  exact point_division (d ≫ p) _ p v j hp g hg d rfl e x y b hb (m+1) z hz

end Plane

end
end ConjectureE.CurveMap
