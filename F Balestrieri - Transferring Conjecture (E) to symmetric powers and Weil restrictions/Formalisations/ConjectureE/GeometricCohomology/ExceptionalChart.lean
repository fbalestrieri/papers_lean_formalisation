import ConjectureE.GeometricCohomology.RatioTest

/-! # The inverse image of the common curve on the ratio chart -/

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

/- The order on the equations places the denominator first. -/
variable {i : D ⟶ X}

theorem Ratios.common [Mono u] (H : Ratios u j g F)
    (hi : ZeroScheme i j p (Fin.cons g F))
    {b : T ⟶ family (Fin r) p} (hb : Factors i (b ≫ first (Fin r) p)) :
    Factors u b := by
  apply factors_coordinates (first (Fin r) p ≫ j)
  intro A _ x c v l hv hc
  obtain ⟨z,hz⟩ := sp_surjective ((x ≫ b) ≫ second (Fin r) p)
  apply (H.test (x ≫ b) hz.symm (by rw [Category.assoc]; exact hc)).mpr
  have he : (x ≫ b ≫ first (Fin r) p) ≫ p = sp (z.comp C) := by
    rw [← scalar_over,hz,Category.assoc,Category.assoc,pullback.condition,Category.assoc,Category.assoc]
  have h := (hi A _ _ c v l hv he (by simp only [Category.assoc,hc])).mp (hb.comp x)
  intro k
  rw [show eval₂Hom (z.comp C) v (F k) = 0 from h k.succ,
    show eval₂Hom (z.comp C) v g = 0 from h 0,mul_zero]

abbrev exceptionalBase (r : ℕ) (i : D ⟶ X) (p : X ⟶ Spec (.of k)) :=
  first (Fin r) (i ≫ p)

abbrev exceptionalProjection (r : ℕ) (i : D ⟶ X) (p : X ⟶ Spec (.of k)) :=
  second (Fin r) (i ≫ p)

theorem Ratios.exceptional [Mono u] (H : Ratios u j g F)
    (hi : ZeroScheme i j p (Fin.cons g F)) :
    ∃ b : family (Fin r) (i ≫ p) ⟶ Z,
      IsPullback b (exceptionalBase r i p) (ambient u) i ∧
        b ≫ projection u = exceptionalProjection r i p := by
  let l := exceptionalBase r i p
  let q := exceptionalProjection r i p
  have he : (l ≫ i) ≫ p = q ≫ ground (Fin r) k := by
    rw [Category.assoc]
    exact pullback.condition
  let ρ := pullback.lift (l ≫ i) q he
  have h₁ : ρ ≫ first (Fin r) p = l ≫ i := pullback.lift_fst ..
  have h₂ : ρ ≫ second (Fin r) p = q := pullback.lift_snd ..
  obtain ⟨b,hb⟩ := H.common hi (b := ρ) ⟨l,h₁.symm⟩
  have hg : b ≫ projection u = q := by rw [projection,← Category.assoc,hb,h₂]
  refine ⟨b,IsPullback.mk' (by rw [ambient,← Category.assoc,hb,h₁]) ?_ ?_,hg⟩
  · intro V a c e₁ e₂
    apply pullback.hom_ext e₂
    change a ≫ q = c ≫ q
    rw [← hg,← Category.assoc a b,← Category.assoc c b,e₁]
  · intro V a c e
    let s := pullback.lift (f := i ≫ p) (g := ground (Fin r) k) c (a ≫ projection u)
      (by rw [← Category.assoc,← e,Category.assoc,ambient_over,Category.assoc a (projection u)])
    refine ⟨s,?_,pullback.lift_fst ..⟩
    rw [← cancel_mono u,Category.assoc,hb]
    apply pullback.hom_ext
    · change (s ≫ ρ) ≫ first (Fin r) p = a ≫ ambient u
      rw [Category.assoc,h₁,← Category.assoc,show s ≫ l = c from pullback.lift_fst ..,← e]
    · change (s ≫ ρ) ≫ second (Fin r) p = a ≫ projection u
      rw [Category.assoc,h₂]
      exact pullback.lift_snd ..

end
end ConjectureE.GeometricCohomology
