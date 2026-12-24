import ConjectureE.GeometricCohomology.SingularPurityCharts
import Mathlib.Analysis.Normed.Module.Connected

/-! # Cohomology of a linear subspace complement -/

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

abbrev punct (F : Type) [Zero F] : Set F := ({0} : Set F)ᶜ

abbrev slice (E F : Type) [Zero F] : Set (E × F) := Prod.snd ⁻¹' punct F

abbrev normal (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    space (slice E F) ⟶ space (punct F) :=
  TopCat.ofHom ⟨fun v => ⟨v.val.2,v.property⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

abbrev axis (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    space (punct F) ⟶ space (slice E F) :=
  TopCat.ofHom ⟨fun v => ⟨(0,v.val),v.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

def squeeze (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] :
    TopCat.Homotopy (normal E F ≫ axis E F) (𝟙 _) where
  toContinuousMap :=
    ⟨fun p => ⟨(p.1.val • p.2.val.1,p.2.val.2),p.2.property⟩,
      by fun_prop⟩
  map_zero_left x := Subtype.ext (Prod.ext (zero_smul ℝ x.val.1) rfl)
  map_one_left x := Subtype.ext (Prod.ext (one_smul ℝ x.val.1) rfl)

theorem normal_bijective (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (restrict (normal E F) K n) :=
  Lefschetz.Support.restrict_bijective _ (axis E F) (squeeze E F)
    (TopCat.Homotopy.refl _) K n

theorem punct_connected [FiniteDimensional ℝ F] (h : 1 < finrank ℝ F) :
    PathConnectedSpace (punct F) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank h) 0)

theorem slice_connected [FiniteDimensional ℝ F] (h : 1 < finrank ℝ F) :
    PathConnectedSpace (slice E F) := by
  haveI := punct_connected h
  refine ⟨⟨axis E F (Classical.arbitrary (punct F))⟩,fun x y => ?_⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (normal E F x) (normal E F y)
  exact ⟨(((squeeze E F).evalAt x).symm.trans (p.map (axis E F).hom.continuous)).trans
    ((squeeze E F).evalAt y)⟩

end Node.Purity

end
end ConjectureE.GeometricCohomology
