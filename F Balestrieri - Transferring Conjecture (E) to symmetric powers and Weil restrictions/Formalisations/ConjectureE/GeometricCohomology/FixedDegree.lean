import ConjectureE.Hypersurface.MarkedBertini

/-! # Fixed-degree Bertini for successive smooth sections -/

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

/-- Compute the relative dimension at a smooth point from the dimensions
of the source and the parameter space. -/
theorem dimAt_comp (f : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation f]
    (r : Spec (.of R) ⟶ Spec (.of k)) [SmoothOfRelativeDimension d r]
    [h : SmoothOfRelativeDimension (m+d) (f ≫ r)] (x : X) (hx : x ∈ f.smoothLocus) :
    DimAt m f x := by
  let U := f.smoothLocus
  haveI : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun v _ => v.property
  obtain ⟨V,i,l,hi,⟨y,hy⟩,hl⟩ := local_dimension (U.ι ≫ f) ⟨x,hx⟩
  have hd := smoothOfRelativeDimension_comp l d (i ≫ U.ι ≫ f) r
  have hv := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+d)) h (i ≫ U.ι)
  simp only [Category.assoc] at hd hv
  have he := Nat.add_right_cancel (dimension_unique _ y hd hv)
  subst l
  exact ⟨V,i ≫ U.ι,inferInstance,⟨y,congrArg U.ι hy⟩,by rwa [Category.assoc]⟩

theorem general_fibre [IsDomain R] [CharZero k] (f : X ⟶ Spec (.of R))
    [IsProper f] [LocallyOfFinitePresentation f]
    (r : Spec (.of R) ⟶ Spec (.of k)) [SmoothOfRelativeDimension d r]
    [h : SmoothOfRelativeDimension (m+d) (f ≫ r)] :
    ∃ g : R, g ≠ 0 ∧
      ∀ {V Y : Scheme.{0}} {a : V ⟶ Spec (.of R)} {j : Y ⟶ X} {π : Y ⟶ V},
        (∀ v, a v ∈ PrimeSpectrum.basicOpen g) → IsPullback j π f a →
        SmoothOfRelativeDimension m π := by
  haveI := SmoothOfRelativeDimension.smooth d r
  haveI := SmoothOfRelativeDimension.smooth (m+d) (f ≫ r)
  have he (x : X) (hx : f x = genericPoint ↥(Spec (.of R))) : DimAt m f x :=
    dimAt_comp (m := m) (d := d) f r x (GenericSmoothness.smooth_along_generic f r x hx)
  obtain ⟨g,hg,h'⟩ := smooth_shrink f _ he
  rw [genericPoint_eq_bot_of_affine] at hg
  exact ⟨g,fun h => hg (Ideal.mem_bot.mpr h),fun hv sq => h' sq hv⟩

/-- The diagonal system of pure powers is base-point free in every
positive degree. -/
def pureSystem [SmoothOfRelativeDimension (m+1) p] (hj : j ≫ projectiveStructure k n = p)
    (hd : 0 < d) : MarkedSystem j ∅ where
  I := Fin (n+1)
  d := d
  hd := hd
  fixed := 0
  terms i := MvPolynomial.X i ^ d
  hom := isHomogeneous_zero _ _ _
  hom_terms i := by simpa only [one_mul] using (isHomogeneous_X k i).pow d
  marked _ h := h.elim
  double _ _ h := h.elim
  away x _ := by
    obtain ⟨C,_⟩ := Coordinates.exists_standard (m := m+1) j hj x
    have H : ((MvPolynomial.X C.i : Poly k)^d).IsHomogeneous d := by
      simpa only [one_mul] using (isHomogeneous_X k C.i).pow d
    refine ⟨C.i,?_⟩
    rw [C.mem H hd,Coordinates.eval,map_pow,eval₂Hom_X',C.hi,one_pow]
    exact C.z.2.one_notMem

/-- Bertini with fixed degree and control of the dimension. The system
may also have finitely many base points with prescribed first jets. -/
theorem member [CharZero k] [IsClosedImmersion j]
    [hp : SmoothOfRelativeDimension (m+1) p] [IsProper p] [GeometricallyIntegral p]
    (hj : j ≫ projectiveStructure k n = p) (hm : 1 ≤ m) (B : MarkedSystem j M) :
    ∃ (a : B.I → k) (Y : Scheme.{0}) (u : Y ⟶ X),
      IsClosedImmersion u ∧ Cut u j p (B.member a) ∧
        SmoothOfRelativeDimension m (u ≫ p) ∧ GeometricallyIntegral (u ≫ p) := by
  haveI : IsAffineHom (first B.I p) :=
    MorphismProperty.pullback_fst p (ground B.I k) inferInstance
  obtain ⟨Z,v,hv,H⟩ := exists_cut (first B.I p ≫ j) (second B.I p) B.form_homogeneous
  haveI := SmoothOfRelativeDimension.smooth (m+1) p
  haveI := polynomial_dimension k B.I
  haveI ht := B.total_dimension (m := m) hj H
  rw [← Category.assoc] at ht
  obtain ⟨g,hg,h⟩ := general_fibre (m := m) (d := Fintype.card B.I)
    (v ≫ second B.I p) (ground B.I k)
  obtain ⟨a,ha⟩ : ∃ a, MvPolynomial.eval a g ≠ 0 := by
    by_contra! h
    exact hg (MvPolynomial.funext fun v => by rw [h,map_zero])
  have sq := IsPullback.of_hasPullback v (graph p a)
  have hc := H.change_parameters sq (MvPolynomial.eval a) (graph_second (p := p) a)
  rw [graph_first_assoc] at hc
  haveI hd := h (fun x => by
    rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
    exact mt (closed_preimage (MvPolynomial.eval a) g).mp ha)
      (sq.paste_vert (graph_square (p := p) a))
  haveI := SmoothOfRelativeDimension.smooth m (pullback.snd v (graph p a) ≫ p)
  exact ⟨a,_,_,inferInstance,hc,hd,hc.integral (FibreEmbedding.of_field hj)
    (m := m+1) (by omega) (B.member_homogeneous a) B.hd⟩

theorem bertini_degree [CharZero k] [IsClosedImmersion j]
    [SmoothOfRelativeDimension (m+1) p] [IsProper p] [GeometricallyIntegral p]
    (hj : j ≫ projectiveStructure k n = p) (hm : 1 ≤ m) (hd : 0 < d) :
    ∃ (F : Poly k) (Y : Scheme.{0}) (u : Y ⟶ X), F.IsHomogeneous d ∧
      IsClosedImmersion u ∧ Cut u j p F ∧ SmoothOfRelativeDimension m (u ≫ p) ∧
      GeometricallyIntegral (u ≫ p) := by
  let B := pureSystem (m := m) hj hd
  obtain ⟨a,Y,u,hu,H⟩ := member hj hm B
  exact ⟨B.member a,Y,u,B.member_homogeneous a,hu,H⟩

end
end ConjectureE.GeometricCohomology
