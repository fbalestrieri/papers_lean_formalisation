import ConjectureE.GeometricCohomology.MovingLocus

/-! # Smoothness of the family of combinations -/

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

theorem moving_dimensions [hp : SmoothOfRelativeDimension (m+r+1) p] :
    SmoothOfRelativeDimension (m+r+r+1) (second (Fin r) p ≫ ground (Fin r) k) := by
  haveI : SmoothOfRelativeDimension r (ground (Fin r) k) := by
    simpa only [Fintype.card_fin] using polynomial_dimension k (Fin r)
  haveI := dimension_on_pullback (IsPullback.of_hasPullback p (ground (Fin r) k)) hp
  rw [show m+r+r+1 = m+r+1+r by omega]
  exact smoothOfRelativeDimension_comp _ _ _ _

/-- On the base locus the common smooth zero scheme forces the
first equation to have nonzero differential. Off it, a parameter
derivative is nonzero. -/
theorem moving_dimension [IsClosedImmersion i] [Mono u]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [SmoothOfRelativeDimension m (i ≫ p)]
    (hj : j ≫ projectiveStructure k n = p) (H : ZeroScheme i j p (Fin.cons g F))
    (hu : Cut u (first (Fin r) p ≫ j) (second _ p) (movingForm g F)) :
    SmoothOfRelativeDimension (m+r+r) (u ≫ second (Fin r) p ≫ ground (Fin r) k) := by
  haveI : SmoothOfRelativeDimension r (ground (Fin r) k) := by
    simpa only [Fintype.card_fin] using polynomial_dimension k (Fin r)
  haveI := moving_dimensions (m := m) (r := r) (p := p)
  rw [dimAt_iff]
  intro y
  by_cases hy : u y ∈ Set.range (overMap i p (ground (Fin r) k))
  · obtain ⟨V,l,hl,hr,hs⟩ := moving_smooth_along (m := m) H hu hy
    refine ⟨V,l,hl,hr,?_⟩
    rw [← Category.assoc u,← Category.assoc l]
    exact smoothOfRelativeDimension_comp _ _ _ _
  obtain ⟨D,_⟩ := Coordinates.exists_standard (m := m+r+1) j hj (first (Fin r) p (u y))
  obtain ⟨z,hz,he⟩ := Scheme.exists_preimage_of_isPullback (D.param_square hj (Fin r))
    D.z (u y) D.at_point
  have hc : D.paramChart hj (Fin r) ≫ first (Fin r) p ≫ j =
      affinePoint (C.comp D.r) (C ∘ D.v) D.i (by simp [D.hi]) := by
    rw [← Category.assoc,D.param_fst,Category.assoc,D.coord,sp,affinePoint_natural]
  have hb := D.param_snd hj (Fin r)
  have h := hu _ _ _ _ _ _ _ hb hc
  have hm : ∃ a, C (D.eval (F a)) ∉ z.asIdeal := by
    by_contra! hF
    apply hy
    rw [← he]
    apply H.moving.point hb hc
    refine Fin.cases ?_ (fun a => ?_)
    · exact (h.range_iff z).mp ⟨y,he.symm⟩
    · change eval₂Hom (MvPolynomial.map D.r) (C ∘ D.v) (MvPolynomial.map C (F a)) ∈ _
      rw [Hypersurface.eval_map,Monic.Parameters.map_comp_C,← Hypersurface.eval_comp]
      exact hF a
  obtain ⟨a,ha⟩ := hm
  rw [moving_evaluate] at h
  exact equation_dimAt (D.param_base hj _) h (affine_transverse _ _ _ _ a ha) he.symm

end
end ConjectureE.GeometricCohomology
