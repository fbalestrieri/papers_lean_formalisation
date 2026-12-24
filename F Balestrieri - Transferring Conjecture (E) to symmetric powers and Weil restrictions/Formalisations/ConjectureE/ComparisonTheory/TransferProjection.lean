import ConjectureE.ComparisonTheory.TransferClosedPoint
import ConjectureE.ComparisonTheory.ProjectionTest

/-! # Effacement of a singular class on an étale coordinate chart -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System ConjectureE.ComparisonTheory
open Lefschetz.Analytic

open ConjectureE.EtaleScheme Node Node.Cohomology

def EffacedAt (p : X ⟶ Spec CField) (s : Singular (points p) (ZMod n) k) (x : X) : Prop :=
  ∃ (T : Scheme.{0}) (v : T ⟶ X) (_ : Etale v) (_ : IsAffine T),
    x ∈ Set.range v ∧ restrict (analyticMap v (p := p) rfl) (ZMod n) k s = 0

theorem EffacedAt.of_projection (f : Y ⟶ X) [IsFinite f] (p : X ⟶ Spec CField)
    [AlgebraicGeometry.IsIntegral X] [Smooth p] [IsAffine X] [ContractibleSpace (Pt p)]
    [Smooth q] (hf : f ≫ p = q) {W : Scheme.{0}} (w : W ⟶ Y)
    [Etale w] (s : Singular (points q) (ZMod n) k) (hk : 0 < k)
    (hs : restrict (analyticMap w (p := q) rfl) (ZMod n) k s = 0)
    (x : Y) (hx : IsClosed ({x} : Set Y))
    (hj : ∃ (V : X.Opens) (_ : f x ∈ V), Etale (pullback.snd f V.ι))
    (hw : ∀ z, f z = f x → z ≠ x → z ∈ Set.range w) :
    EffacedAt q s x := by
  subst q
  obtain ⟨V,hV,hv⟩ := hj
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : AlgebraicGeometry.IsNoetherian X :=
    (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨inferInstance,inferInstance⟩
  haveI : QuasiCompact (V.ι ≫ p) := by
    haveI : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
    infer_instance
  exact closed_point f V.ι p w s hk hs x hx ⟨⟨f x,hV⟩,rfl⟩ hw

theorem EffacedAt.chart (proj : ProjectionTest) (gen : GenericEffacement n r)
    {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [hA : Algebra.IsStandardSmoothOfRelativeDimension m ℂ A]
    (x : Spec (.of A)) (hx : IsClosed ({x} : Set (Spec (.of A))))
    (hk : 0 < k) (hr : k ≤ r)
    (s : Singular (points (sp (algebraMap ℂ A))) (ZMod n) k) :
    EffacedAt (sp (algebraMap ℂ A)) s x := by
  haveI := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m (R := ℂ) (S := A)
  haveI := SmoothDimension.standard_map _ ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).mpr hA)
  haveI := SmoothOfRelativeDimension.smooth m (sp (algebraMap ℂ A))
  haveI := (affine_isIntegral_iff (.of A)).mpr inferInstance
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  have he : (MvPolynomial.aeval (R := ℂ) F.t).toRingHom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) F.t).toRingHom)).mp
    apply (Etale.iff_smoothOfRelativeDimension_zero _).mpr
    apply dimension_of_coordinates F.t F.diff F.diff_t
    rw [zero_add]
    infer_instance
  obtain ⟨W,w,_,_,_,hs⟩ := gen (sp (algebraMap ℂ A)) k hk hr s
  obtain ⟨B,p,_,_,_,_,f,_,_,hf,hj,hw⟩ := proj A m F.t he x hx w
  exact EffacedAt.of_projection f p hf w s hk hs x hx hj hw

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
