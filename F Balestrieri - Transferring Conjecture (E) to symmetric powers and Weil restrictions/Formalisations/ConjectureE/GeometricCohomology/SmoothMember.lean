import ConjectureE.GeometricCohomology.MovingSmooth
import ConjectureE.GeometricCohomology.PartialIntersections

/-! # Bertini for a smooth complete-intersection base locus -/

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

/-- A smooth hypersurface through the given smooth complete
intersection. The new equation replaces the first generator and the
others cut out the original scheme inside it. -/
theorem ZeroScheme.smooth_member [CharZero k] [IsClosedImmersion j]
    [IsClosedImmersion i] [IsProper p] [GeometricallyIntegral p]
    [SmoothOfRelativeDimension (m+r+1) p] [SmoothOfRelativeDimension m (i ≫ p)]
    (H : ZeroScheme i j p (Fin.cons g F))
    (hj : j ≫ projectiveStructure k n = p) (hg : g.IsHomogeneous d)
    (hF : ∀ a, (F a).IsHomogeneous d) (hd : 0 < d) (hm : 1 ≤ m) :
    ∃ (f : Poly k) (Y : Scheme.{0}) (a : Y ⟶ X),
      f.IsHomogeneous d ∧ IsClosedImmersion a ∧ Cut a j p f ∧
        SmoothOfRelativeDimension (m+r) (a ≫ p) ∧ GeometricallyIntegral (a ≫ p) ∧
        ∃ b : D ⟶ Y, b ≫ a = i ∧ ZeroScheme b (a ≫ j) (a ≫ p) F := by
  haveI : IsAffineHom (first (Fin r) p) :=
    MorphismProperty.pullback_fst p (ground (Fin r) k) inferInstance
  have hf : (movingForm g F).IsHomogeneous d := combine_homogeneous hg hF _ _
  obtain ⟨Z,u,hu,H'⟩ := exists_cut (first (Fin r) p ≫ j) (second _ p) hf
  haveI := SmoothOfRelativeDimension.smooth (m+r+1) p
  haveI : SmoothOfRelativeDimension r (ground (Fin r) k) := by
    simpa only [Fintype.card_fin] using polynomial_dimension k (Fin r)
  haveI ht := moving_dimension (m := m) hj H H'
  rw [← Category.assoc] at ht
  obtain ⟨w,hw,h⟩ := general_fibre (m := m+r) (d := r)
    (u ≫ second (Fin r) p) (ground (Fin r) k)
  obtain ⟨t,ht⟩ : ∃ t, MvPolynomial.eval t w ≠ 0 := by
    by_contra! h
    exact hw (MvPolynomial.funext fun v => by rw [h,map_zero])
  have sq := IsPullback.of_hasPullback u (graph p t)
  have hc := H'.change_parameters sq (MvPolynomial.eval t) (graph_second (p := p) t)
  rw [graph_first_assoc,moving_special] at hc
  haveI hs := h (fun x => by
    rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
    exact mt (closed_preimage (MvPolynomial.eval t) w).mp ht)
      (sq.paste_vert (graph_square (p := p) t))
  haveI := SmoothOfRelativeDimension.smooth (m+r) (pullback.snd u (graph p t) ≫ p)
  have ht' : (memberForm g F t).IsHomogeneous d := combine_homogeneous hg hF _ _
  exact ⟨_,_,_,ht',inferInstance,hc,hs,hc.integral (FibreEmbedding.of_field hj)
    (m := m+r+1) (by omega) ht' hd,(H.combine_member t).residual hc⟩

end
end ConjectureE.GeometricCohomology
