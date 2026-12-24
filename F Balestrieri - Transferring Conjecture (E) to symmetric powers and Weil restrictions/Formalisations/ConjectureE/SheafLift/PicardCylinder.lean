import ConjectureE.SheafLift.PicardRestrictions
import ConjectureE.LineDescent.CylinderDatum
import ConjectureE.SheafLift.RelativeLineBrauer

/-! # Triviality in degree one near each complete affine-line fibre -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

open scoped Polynomial
open Family ZeroCycle

variable {k R : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R]

theorem lift_polynomial {L : Type} [CommRing L] [Algebra L R[X]] [Algebra.Etale L R[X]]
    [IsNoetherianRing R] (x : PrimeSpectrum R)
    [UniqueFactorizationMonoid (Localization.AtPrime x.asIdeal)]
    (v : Sec (nextObj (gm L)) (test L R[X])) :
    ∃ r ∉ x.asIdeal, ∀ (D : Type) [CommRing D] [Algebra L D] [Algebra R[X] D]
      [IsScalarTower L R[X] D] [Algebra.Etale L D], IsUnit (algebraMap R[X] D (Polynomial.C r)) →
        ∃ w, atTest (proj (gm L)) (test L D) w =
          res _ (arrow (incl L R[X] D)) v := by
  obtain ⟨B,_,_,_,_,_,_,y,hy⟩ := affine_lift (proj (gm L)) v
  obtain ⟨d,h⟩ := datum hy
  obtain ⟨s,hs,b,hb,e⟩ := LineDescent.cylinder_solution x.asIdeal d h.equation
  exact ⟨s,hs,h.after_base_change hy e hb⟩

theorem local_cylinder (p : space R ⟶ space k) [Smooth p] (c : H (space R[X]))
    (x : PrimeSpectrum R) :
    ∃ r ∉ x.asIdeal,
      cohomologicalPullback (spec (algebraMap R[X] (Localization.Away (Polynomial.C r)))) 1 c = 0 := by
  let A := R[X]
  obtain ⟨z,rfl⟩ := onto c
  haveI : UniqueFactorizationMonoid (Localization.AtPrime x.asIdeal) :=
    (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      (Projection.factorial_stalk p x)
  haveI : IsAffine (Brauer.topTest (space R)).left := inferInstanceAs (IsAffine (Spec (.of R)))
  haveI : IsNoetherianRing Γ(space R,⊤) := Support.noetherian p (Brauer.topTest _)
  haveI : IsNoetherianRing R :=
    isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  obtain ⟨s,hs,h⟩ := lift_polynomial x (value z (test A A))
  let D := Localization.Away (Polynomial.C s)
  obtain ⟨w,hw⟩ := h D (IsLocalization.Away.algebraMap_isUnit (Polynomial.C s))
  rw [res_value] at hw
  exact ⟨s,hs,restrict_zero (z := z) (U := test A D) ⟨w,hw⟩⟩

abbrev basicMap {D : Type} [CommRing D] (r : D) :=
  spec (algebraMap D (Localization.Away r))

omit [IsDomain R] in
theorem basic_mem (x : PrimeSpectrum R) (r : R) :
    x ∈ Set.range (basicMap r) ↔ r ∉ x.asIdeal := by
  have H := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  exact eq_iff_iff.mp congr(x ∈ $H)

omit [IsDomain R] in
theorem factor_basic (a : T ⟶ space R[X]) (r : R) (u : T ⟶ space (Localization.Away r))
    (h : a ≫ spec (algebraMap R R[X]) = u ≫ basicMap r) :
    ∃ b : T ⟶ space (Localization.Away (Polynomial.C r)), b ≫ basicMap (Polynomial.C r) = a := by
  have he : Set.range a ⊆ Set.range (basicMap (Polynomial.C r)) := by
    rintro _ ⟨x,rfl⟩
    have e : (spec (algebraMap R R[X])) (a x) ∈ Set.range (basicMap r) :=
      ⟨u x,congrArg (fun m : T ⟶ space R => m x) h.symm⟩
    exact (basic_mem _ _).mpr ((basic_mem (R := R) _ r).mp e)
  exact ⟨_,IsOpenImmersion.lift_fac _ _ he⟩

theorem cylinder_near (p : X ⟶ space k) [Smooth p]
    {f : T ⟶ X} {q : T ⟶ line k} (sq : IsPullback q f (lineBase k) p)
    (c : H T) (x : X) :
    ∃ (D : Scheme.{0}) (j : D ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      ∀ (Z : Scheme.{0}) (a : Z ⟶ T) (u : Z ⟶ D),
        a ≫ f = u ≫ j → cohomologicalPullback a 1 c = 0 := by
  obtain ⟨B,hB,i,hi,y,rfl⟩ := integral_chart p x
  letI : Algebra k B := (Spec.preimage (i ≫ p)).hom.toAlgebra
  obtain ⟨l,Hl⟩ := line_after_change p B i (Spec.map_preimage _).symm sq
  obtain ⟨r,hr,hc⟩ := local_cylinder (i ≫ p) (cohomologicalPullback l 1 c) y
  obtain ⟨s,hs⟩ := (basic_mem y r).mpr hr
  refine ⟨_,basicMap r ≫ i,inferInstance,⟨s,congrArg i hs⟩,fun Z a u e => ?_⟩
  let b := Hl.lift a (u ≫ basicMap r) (e.trans (Category.assoc ..).symm)
  obtain ⟨w,hw⟩ := factor_basic b r u (Hl.lift_snd ..)
  rw [← show b ≫ l = a from Hl.lift_fst ..,← hw,cohomologicalPullback_comp,
    cohomologicalPullback_comp,hc,map_zero]

end
end ConjectureE.SheafLift.Pic
