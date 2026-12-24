import ConjectureE.CurveMap.PlaneBaseChange
import ConjectureE.Ultra.PointAgreement

/-! # Point agreement obtained from plane charts -/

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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S]
    {X : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (t : space R ⟶ space k)
    (u : U ⟶ space S)
    (g : U ⟶ X) (hg : g ≫ p = (u ≫ spec (scalar S (R := R))) ≫ t)
    (em : Mono (pullback.lift g (u ≫ spec (scalar S (R := R))) hg))

include em in
omit [IsProper p] in
theorem fibre_map {L : Type} [Field L] [Algebra k L] (r : R →+* L)
    (hr : spec r ≫ t = toBase k L) :
    ∃ i : fibre u r ⟶ extended L p, i ≫ projection L p = fst u r ≫ g ∧
      i ≫ structureMap L p = snd u r ∧ Mono i := by
  let l := u ≫ spec (scalar S (R := R))
  have he : (fst u r ≫ g) ≫ p = snd u r ≫ toBase k L := by
    rw [Category.assoc,hg,← Category.assoc]
    have h : fst u r ≫ l = snd u r ≫ spec r := pullback.condition
    rw [h,Category.assoc,hr]
  let i := pullback.lift _ _ he
  refine ⟨i,pullback.lift_fst ..,pullback.lift_snd ..,⟨?_⟩⟩
  intro T a b e
  have eq := congrArg (· ≫ projection L p) e
  have eq' := congrArg (· ≫ structureMap L p) e
  dsimp only [i,projection,structureMap] at eq eq'
  simp only [Category.assoc,pullback.lift_fst,pullback.lift_snd] at eq eq'
  change a ≫ snd u r = b ≫ snd u r at eq'
  apply pullback.hom_ext
  · apply (cancel_mono (pullback.lift g l hg)).mp
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.lift_fst]
      exact eq
    simp only [Category.assoc,pullback.lift_snd,l,pullback.condition]
    rw [← Category.assoc,← Category.assoc b,eq']
  exact eq'

variable {b : PowerBasis R[X] S} {P : Movement b} {m : ℕ}
    {F : Type} [Field F] {a : R →+* F} (E : Division b P m a)
    [IsOpenImmersion u] [IsAffine U] [Etale (u ≫ spec (algebraMap R[X] S))]
    (x y : space R ⟶ U) (hx : x ≫ u = spec P.a.ev) (hy : y ≫ u = spec P.c.ev)

include em hx hy in
theorem agreement [CharZero k] [Nontrivial S] :
    Ultra.Agreement p (m+1) (spec E.structureMap ≫ x ≫ g)
      (spec E.structureMap ≫ y ≫ g) := by
  intro L _ _ z h₁ h₂ χ
  haveI : CharZero L := Algebra.charZero_of_charZero k L
  let f := (Spec.preimage z).hom
  let r := f.comp E.structureMap
  have he : spec r = z ≫ spec E.structureMap := by
    rw [← spec_comp]
    exact congrArg (· ≫ spec E.structureMap) (Spec.map_preimage z)
  have hr : spec r ≫ t = toBase k L := by
    rw [he,← h₁,Category.assoc,Category.assoc,Category.assoc,Category.assoc,hg,
      ← Category.assoc x,← Category.assoc x,hx,spec_comp,Mark.comm]
    change _ = _ ≫ _ ≫ Spec.map (𝟙 _) ≫ _
    rw [Spec.map_id,Category.id_comp]
  obtain ⟨i,hi,hs,hm⟩ := fibre_map p t u g hg em r hr
  obtain ⟨q,hq,het⟩ := horizontal_exists u r
  haveI := fibre_affine u r
  haveI := line_ft L
  haveI : LocallyOfFiniteType (i ≫ structureMap L p) := by rw [hs,← hq.1]; infer_instance
  haveI := locallyOfFiniteType_of_comp i (structureMap L p)
  haveI := isSeparated_of_injective i i.injective
  haveI := LocallyQuasiFinite.of_finite_preimage_singleton i
    (fun z => (Set.finite_singleton z).preimage i.injective.injOn)
  obtain ⟨x',hx',ex⟩ := marked_lift u r P.a x hx
  obtain ⟨y',hy',ey⟩ := marked_lift u r P.c y hy
  obtain ⟨c,hc⟩ := specialized E f u q hq (structureMap L p) i hs x' y' hx' hy'
  have e1 : RationalPoint.image _ _ i hs x' =
      (⟨liftPoint p _ h₁,pullback.lift_snd ..⟩ : RationalPoint (structureMap L p)) := by
    apply Subtype.ext
    apply pullback.hom_ext
    · change (x'.val ≫ i) ≫ projection L p = pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [Category.assoc,hi,← Category.assoc,ex,he,pullback.lift_fst]
      simp only [Category.assoc]
    exact (RationalPoint.image _ _ i hs x').property.trans (pullback.lift_snd ..).symm
  have e2 : RationalPoint.image _ _ i hs y' =
      (⟨liftPoint p _ h₂,pullback.lift_snd ..⟩ : RationalPoint (structureMap L p)) := by
    apply Subtype.ext
    apply pullback.hom_ext
    · change (y'.val ≫ i) ≫ projection L p = pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [Category.assoc,hi,← Category.assoc,ey,he,pullback.lift_fst]
      simp only [Category.assoc]
    exact (RationalPoint.image _ _ i hs y').property.trans (pullback.lift_snd ..).symm
  rw [e1,e2] at hc
  apply sub_eq_zero.mp
  unfold Ultra.valueAt
  rw [← map_sub,hc,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

end Plane

end
end ConjectureE.CurveMap
