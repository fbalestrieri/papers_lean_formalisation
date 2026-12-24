import ConjectureE.GeometricCohomology.Restriction.HyperplaneKernel

/-! # The dimensions of polynomial and holomorphic sections -/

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

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

open Module LinearMap

section Estimates

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  [Module.Finite ℂ V]

theorem upper [Module.Finite ℂ U] [Module.Finite ℂ W] (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W)
    (h : ∀ b, g b = 0 → b ∈ range f) :
    finrank ℂ V ≤ finrank ℂ U + finrank ℂ W := by
  have h₁ := (Submodule.finrank_mono (show ker g ≤ range f from fun b hb => h b hb)).trans
    f.finrank_range_le
  have h₂ := (range g).finrank_le
  have h₃ := g.finrank_range_add_finrank_ker
  omega

theorem lower (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : ∀ x, g (f x) = 0) :
    finrank ℂ U + finrank ℂ W ≤ finrank ℂ V := by
  have h₁ := Submodule.finrank_mono (show range f ≤ ker g by rintro _ ⟨x,rfl⟩; exact h x)
  have h₂ := finrank_range_of_inj hf
  have h₃ := g.finrank_range_add_finrank_ker
  have h₄ : finrank ℂ (range g) = finrank ℂ W := by rw [range_eq_top.mpr hg,finrank_top]
  omega

end Estimates

def analyticRank (k : ℕ) := finrank ℂ (LocalSections hj k)
def polyRank (k : ℕ) := finrank ℂ (polynomial hj k)

def excess (k d : ℕ) : ℤ :=
  (polyRank hj d : ℤ) + (polyRank hj (d+k) : ℤ) - analyticRank hj (d+k)

variable {hj}

include m in
theorem finite_rank [IsClosedImmersion j] [SmoothOfRelativeDimension m p]
    (hj : j ≫ projectiveStructure ℂ n = p) (k : ℕ) : Module.Finite ℂ (LocalSections hj k) := by
  haveI : CompactSpace (Pt p) := compact j hj
  haveI : T2Space (Pt p) := hausdorff j hj
  exact Line.finite_sections (modelled _ m) _

section Hyperplane

variable [IsClosedImmersion j] [IsClosedImmersion i] [SmoothOfRelativeDimension (m+1) p]
  [SmoothOfRelativeDimension m (i ≫ p)] (H : Cut i j p F) (hF : F.IsHomogeneous 1)

include H hF m

theorem poly_lower (hj : j ≫ projectiveStructure ℂ n = p) (d : ℕ) :
    polyRank hj d + polyRank (overCut hj i) (d+1) ≤ polyRank hj (d+1) := by
  haveI := finite_rank (m := m+1) hj (d+1)
  exact lower (U := polynomial hj d) (V := polynomial hj (d+1))
    (W := polynomial (overCut hj i) (d+1))
    (multiplyPoly (polySection_mem hj hF) d) (cutPoly hj i (d+1))
    (multiplyPoly_injective (m := m) (hj := hj) H hF d)
    (cutPoly_surjective hj i (d+1)) (cut_multiply_poly (hj := hj) (d := d) H hF)

theorem analytic_upper (hj : j ≫ projectiveStructure ℂ n = p) (d : ℕ) :
    analyticRank hj (d+1) ≤ analyticRank hj d + analyticRank (overCut hj i) (d+1) := by
  haveI := finite_rank (m := m+1) hj d
  haveI := finite_rank (m := m+1) hj (d+1)
  haveI := finite_rank (m := m) (overCut hj i) (d+1)
  exact upper (multiply (polySection hj hF) d) (cutSection hj i (d+1))
    (cut_kernel (m := m) (hj := hj) (d := d) H hF)

theorem excess_step (hj : j ≫ projectiveStructure ℂ n = p) (k d : ℕ) :
    excess hj k d + excess (overCut hj i) k (d+1) ≤ excess hj k (d+1) := by
  have h₁ := poly_lower (m := m) H hF hj d
  have h₂ := poly_lower (m := m) H hF hj (d+k)
  have h₃ := analytic_upper (m := m) H hF hj (d+k)
  unfold excess
  rw [show d+1+k = d+k+1 by omega]
  omega

end Hyperplane
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
