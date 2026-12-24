import ConjectureE.GeometricCohomology.ExceptionalChart
import ConjectureE.GeometricCohomology.PartialIntersections

/-! # The exceptional product is a smooth relative hypersurface in the ratio chart -/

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

variable {i : D ⟶ X} {b : D' ⟶ Z} {c : D' ⟶ D}

theorem Ratios.denominator (H : Ratios u j g F)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (sq : IsPullback b c (ambient u) i) :
    Cut b (ambient u ≫ j) (projection u) (MvPolynomial.map C g) := by
  intro A _ x a r v l hv hx hc B _ t
  have he : (x ≫ ambient u) ≫ p = sp (a.comp C) := by
    rw [Category.assoc,ambient_over,← Category.assoc,hx,scalar_over]
  have hm := H.on_member x hx hc
  rw [← Category.assoc] at hc
  rw [Hypersurface.eval_map,factors_square sq.flip,Category.assoc,hi.affine he hc]
  constructor
  · intro h
    exact h 0
  · intro h
    refine Fin.cases h ?_
    intro z
    change t (eval₂Hom (a.comp C) v (F z)) = 0
    rw [hm z,map_mul,h,mul_zero]

theorem Ratios.exceptional_equations (H : Ratios u j g F)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (sq : IsPullback b c (ambient u) i) :
    ZeroScheme (b ≫ u) (first (Fin r) p ≫ j) (second _ p)
      (Fin.cons (MvPolynomial.map C g) (ratioTuple g F)) :=
  ZeroScheme.step H (by rw [← Category.assoc]; exact H.denominator hi sq)

/-- Smoothness of the projection above all points of the common
zero scheme. No genericity of the tuple or smoothness of a
particular member is used. -/
theorem Ratios.smooth_exceptional [Mono u] [IsClosedImmersion i] [IsAffineHom j]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]
    (H : Ratios u j g F) (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d)
    {z : Z} (hz : ambient u z ∈ Set.range i) : DimAt (m+1) (projection u) z := by
  obtain ⟨b,sq,hb⟩ := H.exceptional hi
  obtain ⟨t,ht⟩ := hz
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq z t ht.symm
  haveI : IsClosedImmersion b :=
    MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsClosedImmersion i))
  haveI : IsAffineHom (first (Fin r) p) :=
    MorphismProperty.pullback_fst p (ground (Fin r) k) inferInstance
  haveI : SmoothOfRelativeDimension m ((b ≫ u) ≫ second (Fin r) p) := by
    rw [Category.assoc,hb]
    exact dimension_on_pullback (IsPullback.of_hasPullback (i ≫ p) (ground (Fin r) k)) hs
  have hd : SmoothOfRelativeDimension (m+r+1) (second (Fin r) p) :=
    dimension_on_pullback (IsPullback.of_hasPullback p (ground (Fin r) k)) hp
  exact (H.exceptional_equations hi sq).along (m := m) H (fun l => ratio_hom (hF l) hg l)
    (z := w) (y := z) (congrArg u hw.symm) ((dimAt_iff _).mp hd _)

theorem Ratios.exceptional_range [IsClosedImmersion i] (H : Ratios u j g F)
    (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hd : 0 < d) {z : Z} :
    ambient u z ∈ Set.range i ↔ ambient u z ∈ locus j g := by
  let b := pullback.fst (ambient u) i
  have sq := IsPullback.of_hasPullback (ambient u) i
  have cut : Cut b (ambient u ≫ j) (ambient u ≫ p) g :=
    (H.denominator hi sq).map_coefficients (by
      rw [ambient_over,ground,algebraMap_eq])
  have he : (ambient u ≫ j) ≫ projectiveStructure k n = ambient u ≫ p :=
    by rw [Category.assoc,hj]
  have hr := cut.range he hg hd
  change _ ↔ z ∈ locus (ambient u ≫ j) g
  rw [← hr]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq z t ht.symm
    exact ⟨w,hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,congrArg (fun a : pullback (ambient u) i ⟶ X => a w) sq.w.symm⟩

end
end ConjectureE.GeometricCohomology
