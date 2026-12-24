import ConjectureE.GeometricCohomology.Combinations

/-! # Universal combinations along the common zero subscheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {g : MvPolynomial (Fin (n+1)) k}

variable {i : D ⟶ X}

theorem ZeroScheme.point {F : Fin r → Poly R} {q : X ⟶ Spec (.of R)}
    (H : ZeroScheme i j q F) {x : Spec (.of A) ⟶ X}
    {b : R →+* A} {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hb : x ≫ q = sp b) (hc : x ≫ j = affinePoint c v l h)
    {z : Spec (.of A)} (hz : ∀ l, eval₂Hom b v (F l) ∈ z.asIdeal) :
    x z ∈ Set.range i := by
  let e := Ideal.Quotient.mk z.asIdeal
  have hx := (H.affine hb hc e).mpr (fun l => Ideal.Quotient.eq_zero_iff_mem.mpr (hz l))
  haveI := z.2
  let y : PrimeSpectrum (A ⧸ z.asIdeal) := ⟨⊥,Ideal.isPrime_bot⟩
  have he : sp e y = z := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk z.asIdeal) ⊥ = z.asIdeal
    rw [← RingHom.ker_eq_comap_bot,Ideal.mk_ker]
  exact hx.range ⟨y,congrArg x he⟩

theorem ZeroScheme.moving (H : ZeroScheme i j p (Fin.cons g F)) :
    ZeroScheme (overMap i p (ground (Fin r) k)) (first (Fin r) p ≫ j) (second _ p)
      (Fin.cons (movingForm g F) (fun l => MvPolynomial.map C (F l))) := by
  intro B _ x b c v l h hb hc
  have he : (x ≫ first (Fin r) p) ≫ p = sp (b.comp C) := by
    rw [Category.assoc,pullback.condition,← Category.assoc,hb,ground,MvPolynomial.algebraMap_eq,sp_comp]
  rw [← Category.assoc] at hc
  rw [factors_square (over_square i p (ground (Fin r) k)),H B _ _ _ _ l h he hc]
  exact (combine_zero g F C MvPolynomial.X b v).symm

theorem moving_smooth_along [IsClosedImmersion i] [Mono u]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]
    (H : ZeroScheme i j p (Fin.cons g F))
    (hu : Cut u (first (Fin r) p ≫ j) (second _ p) (movingForm g F))
    {z : Z} (hz : u z ∈ Set.range (overMap i p (ground (Fin r) k))) :
    DimAt (m+r) (u ≫ second (Fin r) p) z := by
  obtain ⟨w,hw⟩ := hz
  haveI := dimension_on_pullback (IsPullback.of_hasPullback p (ground (Fin r) k)) hp
  haveI : SmoothOfRelativeDimension m
      (overMap i p (ground (Fin r) k) ≫ second (Fin r) p) := by
    rw [overMap,pullback.lift_snd]
    exact dimension_on_pullback (.of_hasPullback (i ≫ p) (ground (Fin r) k)) hs
  exact H.moving.first_dim (m := m) hu hw.symm ((dimAt_iff _).mp inferInstance _)

end
end ConjectureE.GeometricCohomology
