import ConjectureE.CurveMap.PointDivision
import ConjectureE.Infinitesimal.SquareZeroTriples
import ConjectureE.Implicit.PlaneMarks

/-! # The horizontal coordinate after base change -/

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

abbrev fibre := pullback (u ≫ spec (scalar S (R := R))) (spec r)
abbrev fst : fibre u r ⟶ U := pullback.fst _ _
abbrev snd : fibre u r ⟶ Spec (.of k) := pullback.snd _ _

def Horizontal (q : fibre u r ⟶ Family.line k) : Prop :=
  q ≫ lineBase k = snd u r ∧
  q ≫ spec (Polynomial.mapRingHom r) = fst u r ≫ u ≫ spec (algebraMap R[X] S)

def Marked (a : Mark R S) (x : RationalPoint (snd u r)) : Prop :=
  x.val ≫ fst u r ≫ u = spec (r.comp a.ev)

variable {u r} {q : fibre u r ⟶ Family.line k} (h : Horizontal u r q)
    {a : Mark R S} {x : RationalPoint (snd u r)} (hx : Marked u r a x)

include h in
theorem horizontal_value {F : Type} [Field F] (w : Spec (.of F) ⟶ fibre u r) :
    (Spec.preimage (w ≫ fst u r ≫ u)).hom (Ultra.Plane.x R S) =
      (Spec.preimage (w ≫ q)).hom Polynomial.X := by
  have he := congrArg Spec.preimage (congrArg (w ≫ ·) h.2)
  dsimp only at he
  rw [← Category.assoc,← Category.assoc (fst u r),← Category.assoc w,
    Spec.preimage_comp,Spec.preimage_comp,spec,spec,Spec.preimage_map,Spec.preimage_map] at he
  have ht := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he) Polynomial.X
  change (Spec.preimage (w ≫ q)).hom ((Polynomial.X : R[X]).map r) = _ at ht
  rw [Polynomial.map_X] at ht
  exact ht.symm

include h in
theorem horizontal_const {F : Type} [Field F] (w : Spec (.of F) ⟶ fibre u r) (l : k) :
    (Spec.preimage (w ≫ q)).hom (Polynomial.C l) = (Spec.preimage (w ≫ snd u r)).hom l := by
  have he := congrArg Spec.preimage (congrArg (w ≫ ·) h.1)
  dsimp only at he
  rw [← Category.assoc,Spec.preimage_comp,lineBase,toBase,Spec.preimage_map] at he
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he) l

theorem scalar_value {F : Type} [Field F] (w : Spec (.of F) ⟶ fibre u r) :
    (Spec.preimage (w ≫ fst u r ≫ u)).hom.comp (scalar S (R := R)) =
      (Spec.preimage (w ≫ snd u r)).hom.comp r := by
  have hc : fst u r ≫ u ≫ spec (scalar S (R := R)) = snd u r ≫ spec r := pullback.condition
  have he := congrArg Spec.preimage (congrArg (w ≫ ·) hc)
  dsimp only at he
  rw [← Category.assoc (fst u r),← Category.assoc w,← Category.assoc w (snd u r),
    Spec.preimage_comp,Spec.preimage_comp,spec,spec,Spec.preimage_map,Spec.preimage_map] at he
  exact CommRingCat.hom_ext_iff.mp he

include h hx in
theorem horizontal_at : x.val ≫ q = atMap (r a.t) := by
  suffices he : Spec.preimage (x.val ≫ q) = CommRingCat.ofHom (Polynomial.evalRingHom (r a.t)) by
    exact (Spec.map_preimage _).symm.trans (congrArg Spec.map he)
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro l
    rw [horizontal_const h,x.property]
    change (Spec.preimage (𝟙 (Spec (.of k)))).hom l = Polynomial.eval (r a.t) (Polynomial.C l)
    rw [Polynomial.eval_C,← Spec.map_id,Spec.preimage_map]
    rfl
  change _ = Polynomial.eval (r a.t) Polynomial.X
  unfold Marked at hx
  rw [← horizontal_value h x.val,hx,spec,Spec.preimage_map,Polynomial.eval_X]
  rfl

end Plane

end
end ConjectureE.CurveMap
