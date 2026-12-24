import ConjectureE.GeometricCohomology.Restriction.AffineOpen
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree

/-! # Analytic topology of smooth projective varieties -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra

def overHom (i : Y ⟶ X) (hi : i ≫ p = q) : points q ⟶ points p :=
  TopCat.ofHom ⟨overMap i hi,overMap_continuous i hi⟩

theorem over_comp {a : S ⟶ Spec CField} (i : Y ⟶ X) (l : S ⟶ Y)
    (hi : i ≫ p = q) (hl : l ≫ q = a) (hu : (l ≫ i) ≫ p = a) :
    overHom (l ≫ i) hu = overHom l hl ≫ overHom i hi := by
  ext z
  exact (Category.assoc ..).symm

theorem compact (j : X ⟶ Proj (projGrading ℂ n)) [IsClosedImmersion j]
    (hj : j ≫ projectiveStructure ℂ n = p) : CompactSpace (points p) := by
  haveI := projective_compact n
  exact (closed_embedding_over j hj).compactSpace

theorem hausdorff (j : X ⟶ Proj (projGrading ℂ n)) [IsClosedImmersion j]
    (hj : j ≫ projectiveStructure ℂ n = p) : T2Space (points p) := by
  haveI := projective_hausdorff n
  exact (closed_embedding_over j hj).isEmbedding.t2Space

theorem smooth_chart [SmoothOfRelativeDimension m p] (x : Pt p) :
    ∃ D : OpenPartialHomeomorph (Fin m → ℂ) (Pt p), ChartOn D ∧ x ∈ D.target := by
  obtain ⟨A,i,f,hi,hx,hf,hf'⟩ := SmoothDimension.standard_chart (n := m) p (support x)
  letI : Algebra ℂ A := f.toAlgebra
  obtain ⟨g,hg,hg'⟩ := hf'.exists_etale_mvPolynomial
  let ψ : Polys m →ₐ[ℂ] A := ⟨g,DFunLike.congr_fun hg⟩
  have he : (MvPolynomial.aeval (R := ℂ) (ψ ∘ MvPolynomial.X)).toRingHom.Etale := by
    rw [← MvPolynomial.aeval_unique ψ]
    exact hg'
  obtain ⟨D,hD,hm,_⟩ := character_chart (A := A) i hf x hx _ he
  exact ⟨D,hD,hm⟩

theorem atlas_surface (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 2 p] :
    Support.Atlas (points p) := by
  have he : Module.finrank ℝ (Fin 2 → ℂ) = Module.finrank ℝ Support.Model := by
    simp [Support.Model,Node.Excision.Sphere.E,Module.finrank_prod,Module.finrank_pi_fintype,
      Complex.finrank_real_complex]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq he
  intro x A hA hx
  obtain ⟨D,_,hm⟩ := smooth_chart (m := 2) (p := p) x
  exact Support.chart_at (X := points p) (D.symm.trans e.toHomeomorph.toOpenPartialHomeomorph)
    ⟨hm,Set.mem_univ _⟩ hA hx

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
