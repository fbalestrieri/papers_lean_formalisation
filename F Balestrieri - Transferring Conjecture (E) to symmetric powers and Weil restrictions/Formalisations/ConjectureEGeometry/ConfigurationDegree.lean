import ConjectureEGeometry.ConfigurationOpen
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # Scheme-theoretic degree of the marked configuration correspondence

The finite étale projection on the union of the discriminant opens has
constant rank equal to the number of labels. On each principal open its
algebra has the monic characteristic polynomial as a power-basis presentation.
The rank on the union follows by flat-rank base change.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] markedAlgebra markedScalars

/-- The characteristic polynomial power basis computes the rank on every
flat affine base change on which its discriminant is a unit. -/
theorem affine_marked_finrank (i : ι) (a : A) (R : Type u) [CommRing R] [Algebra (invariantRing k A ι) R]
    [Module.Flat (invariantRing k A ι) R]
    (unit : IsUnit (algebraMap (invariantRing k A ι) R (discriminant (k := k) (ι := ι) a)))
    (x : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[invariantRing k A ι] (markedRing k A ι i))))).finrank x =
      Fintype.card ι := by
  letI : Nontrivial R := x.nontrivial
  let e := openPresentation (k := k) i a R unit
  let b := ((AdjoinRoot.powerBasis' ((characteristic_monic (k := k) (ι := ι) a).map
    (algebraMap (invariantRing k A ι) R))).basis).map e.toLinearEquiv
  letI : Module.Free R (R ⊗[invariantRing k A ι] (markedRing k A ι i)) := Module.Free.of_basis b
  letI : Module.Finite R (R ⊗[invariantRing k A ι] (markedRing k A ι i)) := Module.Finite.of_basis b
  letI : Module.Flat R (R ⊗[invariantRing k A ι] (markedRing k A ι i)) := Module.Flat.of_free
  rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  exact finrank_of_discriminant_unit (k := k) i a R unit

/-- The locally free rank is the number of marks even when the principal
open is disconnected. An actual point on the open ensures its ring is nonzero. -/
theorem discriminantProjection_finrank (i : ι) (a : A)
    (x : Spec (.of (discriminantOpen (k := k) (ι := ι) a))) :
    (discriminantProjection (k := k) i a).finrank x = Fintype.card ι :=
  affine_marked_finrank i a _ (IsLocalization.Away.algebraMap_isUnit _) x

/-- The finite étale configuration projection has degree card ι at every
scheme point of the open configuration locus. -/
theorem configurationProjection_finrank (i : ι) (x : (configurationOpen k A ι).toScheme) :
    (configurationProjection k A ι i).finrank x = Fintype.card ι := by
  let f := markedProjection k A ι i
  let U := configurationOpen k A ι
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  let d := discriminant (k := k) (ι := ι) a
  let R := discriminantOpen (k := k) (ι := ι) a
  let g := Spec.map (CommRingCat.ofHom (algebraMap (invariantRing k A ι) R))
  have hr : g.opensRange = PrimeSpectrum.basicOpen d :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  have incl : g.opensRange ≤ U := hr ▸ le_iSup (fun b : A => PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) b)) a
  let j := IsOpenImmersion.lift U.ι g (by simpa using incl)
  have hj : j ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  have mem : x.1 ∈ g.opensRange := hr ▸ ha
  obtain ⟨z, hz⟩ := mem
  have hx : j z = x := Subtype.ext (by
    change (j ≫ U.ι) z = _
    rw [hj]
    exact hz)
  let e := (discriminantPullbackIso (k := k) i a).symm ≪≫ pullbackSymmetry g f
  have he : e.hom ≫ pullback.snd f g = discriminantProjection (k := k) i a := by
    dsimp [e]
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact discriminantPullbackIso_projection i a
  let u := e.hom ≫ pullback.fst f g
  have pb : IsPullback u (discriminantProjection (k := k) i a) f g := by
    apply IsPullback.of_iso_pullback _ e rfl he
    exact ⟨by rw [← he]; simp only [Category.assoc, pullback.condition]⟩
  have big : IsPullback u (discriminantProjection (k := k) i a) f (j ≫ U.ι) := hj ▸ pb
  have small := big.of_right' (isPullback_morphismRestrict f U).flip
  obtain ⟨finite, etale⟩ := configurationProjection_finite_etale k A ι i
  letI := finite
  letI := etale
  rw [← hx, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ small z]
  exact discriminantProjection_finrank i a z

end
end ConjectureEGeometry.AffineSymmetricPower
