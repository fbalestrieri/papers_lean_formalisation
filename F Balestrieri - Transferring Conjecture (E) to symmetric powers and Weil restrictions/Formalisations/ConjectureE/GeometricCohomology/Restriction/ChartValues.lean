import ConjectureE.GeometricCohomology.Restriction.RationalFormula
import ConjectureE.GeometricCohomology.GraphCharts

/-! # Transferring local powers to transverse discs on an affine chart -/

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

local notation "Idx" => Fin (n+1)
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

variable {hj} {x : Pt p}
  {e : ℕ} {L : Line (arcs p) ι}
  [Algebra ℂ A] {a : Spec (.of A) ⟶ X}
  (ha : a ≫ p = sp (algebraMap ℂ A))

open Topology

theorem normalized_patch {v : Idx → A} {hv : v l = 1}
    (h : a ≫ j = affinePoint (algebraMap ℂ A) v l hv) (hj : j ≫ projectiveStructure ℂ n = p)
    (b : A →ₐ[ℂ] ℂ) : point a ha b ∈ patch hj l := by
  change overMap j hj _ ∈ (parameterHomeo l).target
  rw [parameterHomeo,IsOpenEmbedding.toOpenPartialHomeomorph_target,parameter_image,
    ProjectiveGraph.parameterChart_range,Set.mem_preimage]
  let z := IsLocalRing.closedPoint ℂ
  change ((sp b.toRingHom ≫ a) ≫ j) z ∈ Proj.basicOpen (projGrading ℂ n) (MvPolynomial.X l)
  rw [Category.assoc,h,sp,affinePoint_natural]
  change z ∈ affinePoint (b.toRingHom.comp (algebraMap ℂ A)) (b.toRingHom ∘ v) l
    (by simp [hv]) ⁻¹ᵁ Proj.basicOpen (projGrading ℂ n) (MvPolynomial.X l)
  rw [affinePoint_homogeneous _ _ _ _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X ℂ l),
    MvPolynomial.eval₂Hom_X']
  exact IsLocalRing.notMem_maximalIdeal.mpr (by simp [hv])
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
