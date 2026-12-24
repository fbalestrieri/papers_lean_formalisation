import ConjectureE.SheafLift.GenericUnits
import ConjectureE.PowerFree.ReducedPullback
import ConjectureE.PowerFree.PowerRepresentatives
import ConjectureE.CurveMap.SmoothNormality

/-! # Choosing bounded local representatives modulo powers -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}
local notation "G" => multiplicativeGroup X

variable {m : ℕ} {k : Type} [Field k] (p : X ⟶ space k) [Smooth p]

include p in
theorem noetherian (U : X.Etale) [IsAffine U.left] : IsNoetherianRing Γ(U.left,⊤) := by
  haveI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (U.hom ≫ p)
  exact IsLocallyNoetherian.component_noetherian ⟨_,isAffineOpen_top _⟩

include p in
theorem normal (U : X.Etale) [IsIntegral U.left] [IsAffine U.left] :
    IsIntegrallyClosed Γ(U.left,⊤) := by
  exact @CurveMap.NormalStalks.affine U.left inferInstance
    (CurveMap.normal_smooth (X := U.left) (U.hom ≫ p)) ⊤ (isAffineOpen_top _)
    ⟨⟨Classical.arbitrary U.left,trivial⟩⟩

theorem power_free_ne_zero {A : Type} [CommRing A] [IsDomain A] {a : A}
    (h : PowerFree.Bounded m a) : a ≠ 0 := by
  obtain ⟨d,hd,_,e⟩ := h
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ hd) e

def Reduced (m : ℕ) {U : X.Etale} (c y : Sec (one G) U) : Prop :=
  ∃ (t : Sec (mid G) U) (a : Γ(U.left,⊤)), atTest (step G) U t = (m+1) • y - c ∧
    PowerFree.Bounded m a ∧ gen (mid G) U t = log U a

include p in
theorem Reduced.res [IsIntegral U.left] [IsAffine U.left]
    [IsIntegral V.left] [IsAffine V.left] {c y : Sec (one G) U}
    (h : Reduced m c y) (f : V ⟶ U) :
    Reduced m (res (one G) f c) (res (one G) f y) := by
  obtain ⟨t,a,ht,ha,he⟩ := h
  haveI := noetherian p U
  refine ⟨SheafLift.res (mid G) f t,_,?_,ha.etale _ (app_etale f),?_⟩
  · rw [natural,ht,map_sub,map_nsmul]
  · rw [gen_res,he,log_res f (power_free_ne_zero ha)]

variable [CharZero k]

include p in
theorem reduce_fraction [IsIntegral U.left] [IsAffine U.left] (m : ℕ)
    (t : Sec (mid G) U) (ht : gen (one G) U (atTest (step G) U t) = 0)
    (x : U.left) :
    ∃ (d : Sec (mid G) U) (r s : Γ(U.left,⊤)), x ∈ U.left.basicOpen s ∧
      gen (one G) U (atTest (step G) U d) = 0 ∧
      gen (mid G) U t = (m+1) • gen (mid G) U d + log U r ∧
      PowerFree.Bounded m ((away U s).left.appTop.hom r) := by
  let L := U.left.presheaf.stalk x
  let P := ((isAffineOpen_top U.left).primeIdealOf ⟨x,trivial⟩).asIdeal
  letI := TopCat.Presheaf.algebra_section_stalk U.left.presheaf
    (⟨x,trivial⟩ : (⊤ : U.left.Opens))
  haveI : IsLocalization.AtPrime L P := (isAffineOpen_top U.left).isLocalization_stalk _
  haveI : UniqueFactorizationMonoid (Localization.AtPrime P) :=
    (IsLocalization.algEquiv P.primeCompl L (Localization.AtPrime P)).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      (Projection.factorial_stalk (U.hom ≫ p) x)
  haveI := noetherian p U
  obtain ⟨a,b,ha,hb,he⟩ := unit_fraction ht
  obtain ⟨c,d,r,s,hc,hd,hs,e,H⟩ := PowerFree.local_representative P m ha hb
  have hx : x ∈ U.left.basicOpen s := (U.left.mem_basicOpen s x trivial).mpr
    (IsLocalization.map_units L (⟨s,hs⟩ : P.primeCompl))
  haveI : Nonempty (basic U s).left := ⟨⟨x,hx⟩⟩
  letI := (away U s).left.appTop.hom.toAlgebra
  haveI := basic_algebra (U := U) s
  have hr := H Γ((basic U s).left,⊤) (app_injective (away U s))
  have hr' : r ≠ 0 := (map_ne_zero_iff _ (app_injective (away U s))).mp
    (by
      haveI : IsIntegral (basic U s).left := isIntegral_of_isOpenImmersion (away U s).left
      exact power_free_ne_zero hr)
  refine ⟨representative U c - representative U d,r,s,hx,
    by rw [map_sub,map_sub,rep_step hc,rep_step hd,sub_zero],?_,hr⟩
  have eq := congrArg (log U) e
  rw [log_mul ha (pow_ne_zero _ hd),log_mul (mul_ne_zero hb (pow_ne_zero _ hc)) hr',
    log_mul hb (pow_ne_zero _ hc),log_pow hc,log_pow hd] at eq
  rw [he,map_sub,smul_sub]
  change log U a - log U b =
    (m+1) • log U c - (m+1) • log U d + log U r
  linear_combination (norm := abel) eq
end
end ConjectureE.SheafLift.Support
