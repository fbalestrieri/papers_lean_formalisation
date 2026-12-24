import ConjectureE.GeometricCohomology.SingularPurityHalves

/-! # Normal cohomology in real codimensions two and at least four -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

open Metric
open scoped unitInterval
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def homeoCoh (e : X ≃ₜ Y) (K : Type) [Field K] (n : ℕ) :
    Singular X K n ≃ₗ[K] Singular Y K n :=
  let i : Y ⟶ X := TopCat.ofHom ⟨e.symm,e.symm.continuous⟩
  let r : X ⟶ Y := TopCat.ofHom ⟨e,e.continuous⟩
  LinearEquiv.ofBijective _ (Lefschetz.Support.restrict_bijective i r
    ((show i ≫ r = 𝟙 Y from TopCat.ext e.apply_symm_apply) ▸ TopCat.Homotopy.refl (𝟙 Y))
    ((show r ≫ i = 𝟙 X from TopCat.ext e.symm_apply_apply) ▸ TopCat.Homotopy.refl (𝟙 X)) K n)

def punctureEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : finrank ℝ E = finrank ℝ F) (K : Type) [Field K] (n : ℕ) :
    Singular (space (punct E)) K n ≃ₗ[K] Singular (space (punct F)) K n := by
  let e := ContinuousLinearEquiv.ofFinrankEq h
  exact homeoCoh (X := space (punct E)) (Y := space (punct F))
    (e.toHomeomorph.subtype (fun x => (map_ne_zero_iff e e.injective).symm)) K n

variable [FiniteDimensional ℝ F]

theorem punctured_one (hf : 3 ≤ finrank ℝ F) (K : Type) [Field K] :
    Subsingleton (Singular (space (punct F)) K 1) := by
  let G := Fin (finrank ℝ F - 1) → ℝ
  have he : finrank ℝ F = finrank ℝ (ℝ × G) := by
    simp [G,Module.finrank_prod]; omega
  haveI := punctured_one_prod (F := G) (by simp [G]; omega) K
  exact (punctureEquiv he K 1).injective.subsingleton

theorem punctured_two (hf : 4 ≤ finrank ℝ F) (K : Type) [Field K] :
    Subsingleton (Singular (space (punct F)) K 2) := by
  let G := Fin (finrank ℝ F - 1) → ℝ
  have he : finrank ℝ F = finrank ℝ (ℝ × G) := by
    simp [G,Module.finrank_prod]; omega
  haveI := punctured_one (F := G) (by simp [G]; omega) K
  exact ((suspend G K 0).trans (punctureEquiv he.symm K 2)).surjective.subsingleton

end Node.Purity

end
end ConjectureE.GeometricCohomology
