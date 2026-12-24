import ConjectureE.GeometricCohomology.Jets.ChartAnalytic
import ConjectureE.GeometricCohomology.ProjectiveGraph

/-! # Étale coordinates adapted to smooth morphisms -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace AuxiliaryProduct Monic.Parameters CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

variable {m n d r : ℕ}

open MvPolynomial in
theorem relative_coordinates [Algebra ℂ A] (f : Polys r →+* A)
    (hf : f.IsStandardSmoothOfRelativeDimension m)
    (h : f.comp C = algebraMap ℂ A) :
    ∃ t : Fin (m+r) → A, (aeval (R := ℂ) t).toRingHom.Etale ∧
      ∀ i, t (Fin.natAdd m i) = f (MvPolynomial.X i) := by
  obtain ⟨g,hg,he⟩ := hf.exists_etale_mvPolynomial
  let e : Polys (m+r) ≃ₐ[ℂ] MvPolynomial (Fin m) (Polys r) :=
    (renameEquiv ℂ finSumFinEquiv.symm).trans (sumAlgEquiv ℂ _ _)
  let a := g.comp e.toRingEquiv.toRingHom
  have ha : a.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) he
  have hb (b : ℂ) : a (algebraMap ℂ (Polys (m+r)) b) = algebraMap ℂ A b := by
    change g (e _) = _
    rw [e.commutes,← h,← hg]
    rfl
  let b : Polys (m+r) →ₐ[ℂ] A := ⟨a,hb⟩
  refine ⟨b ∘ MvPolynomial.X,?_,fun i => ?_⟩
  · rw [← MvPolynomial.aeval_unique b]
    exact ha
  · change g (e (MvPolynomial.X _)) = _
    simp [e,← hg]

theorem character_chart [Algebra ℂ A] {p : X ⟶ Spec CField}
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (hi : i ≫ p = sp (algebraMap ℂ A))
    (x : Pt p) (hx : support x ∈ Set.range i) (t : Fin m → A)
    (ht : (MvPolynomial.aeval (R := ℂ) t).toRingHom.Etale) :
    ∃ B : OpenPartialHomeomorph (Fin m → ℂ) (Pt p), ChartOn B ∧ x ∈ B.target ∧
      ∀ z ∈ B.source, ∃ a : A →ₐ[ℂ] ℂ, morphism (B z) = sp a.toRingHom ≫ i ∧
        coordinates t a = z := by
  obtain ⟨e,he⟩ := point_morphism i hi x hx
  obtain ⟨C⟩ := etale_coordinates t ht e
  haveI : Nonempty (A →ₐ[ℂ] ℂ) := ⟨e⟩
  let V := IsOpenEmbedding.toOpenPartialHomeomorph _ (point_embedding i hi)
  let D := C.map.trans V
  have hm : coordinates t e ∈ D.source := by
    refine ⟨C.mem,?_⟩
    change C.map (coordinates t e) ∈ V.source
    rw [show V.source = Set.univ from IsOpenEmbedding.toOpenPartialHomeomorph_source ..]
    exact Set.mem_univ _
  have hab : ∀ᶠ z in 𝓝 (coordinates t e), ChartAt D z ∧ coordinates t (C.map z) = z := by
    filter_upwards [D.open_source.eventually_mem hm,C.analytic,
      eventually_eventually_nhds.mpr C.section_eq] with z hz ha hs
    exact ⟨affine_chart i t (fun w => (C.map w).toRingHom) hz ha
      (hs.mono fun _ hw => ⟨rfl,hw⟩),hs.self_of_nhds⟩
  obtain ⟨U,hU,oU,iU⟩ := mem_nhds_iff.mp hab
  refine ⟨D.restrOpen U oU,fun z hz => (hU hz.2).1.restr _ oU hz.2,?_,
    fun z hz => ⟨C.map z,rfl,(hU hz.2).2⟩⟩
  have H := (D.restrOpen U oU).map_source (show coordinates t e ∈ _ from ⟨hm,iU⟩)
  have hc : D.restrOpen U oU (coordinates t e) = x := (congrArg V C.centre).trans he
  rwa [hc] at H

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
