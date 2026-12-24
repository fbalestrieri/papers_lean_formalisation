import ConjectureE.GeometricCohomology.TupleMesh
import Mathlib.Analysis.Normed.Module.Convex

/-! # Realization of vertex tuples by affine maps of simplices -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

open Metric Filter
open scoped Topology
variable {r : ℝ} {m k : ℕ}

abbrev Simplex (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))

abbrev vertices (n : ℕ) : Tuple (Simplex n) n := stdSimplex.vertex

/-- The affine map sending the standard vertices to the specified tuple. -/
def affine (v : Tuple (Simplex m) n) (t : Simplex n) : Simplex m :=
  ⟨∑ i, t.val i • (v i).val,
    (convex_stdSimplex ℝ _).sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => (v i).property)⟩

theorem affine_continuous (v : Tuple (Simplex m) n) : Continuous (affine v) := by
  apply Continuous.subtype_mk
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem affine_val (v : Tuple (Simplex m) n) (t : Simplex n) :
    (affine v t).val = ∑ i, t.val i • (v i).val := rfl

theorem affine_coord (v : Tuple (Simplex m) n) (t : Simplex n) (k : Fin (m+1)) :
    (affine v t).val k = ∑ i, t.val i * (v i).val k := by
  simp [affine_val,Finset.sum_apply]

theorem affine_comp (v : Tuple (Simplex m) n) (w : Tuple (Simplex n) k) (t : Simplex k) :
    affine v (affine w t) = affine (affine v ∘ w) t := by
  apply Subtype.ext
  ext j
  simp only [affine_coord,Function.comp_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem affine_map (f : Fin (n+1) → Fin (m+1)) (t : Simplex n) :
    affine (vertices m ∘ f) t = stdSimplex.map f t := by
  apply Subtype.ext
  ext j
  rw [affine_coord]
  change _ = FunOnFinite.linearMap ℝ ℝ f t.val j
  simp [FunOnFinite.linearMap_apply_apply,vertices,stdSimplex.vertex,Pi.single_apply,
    Finset.sum_filter,eq_comm]

theorem affine_id (t : Simplex n) : affine (vertices n) t = t :=
  (affine_map id t).trans (stdSimplex.map_id_apply t)

theorem affine_vertex (v : Tuple (Simplex m) n) (i : Fin (n+1)) :
    affine v (vertices n i) = v i := by
  apply Subtype.ext
  ext j
  simp [affine_coord,vertices,stdSimplex.vertex,Pi.single_apply]

theorem affine_face (v : Tuple (Simplex m) (n+1)) (i : Fin (n+2)) (t : Simplex n) :
    affine v (stdSimplex.map i.succAbove t) = affine (face v i) t := by
  rw [← affine_map,affine_comp]
  congr 1
  funext j
  exact affine_vertex v (i.succAbove j)

def mean (m : ℕ) : Centre (Simplex m) :=
  fun _ v => affine v stdSimplex.barycenter

theorem affine_preserves (v : Tuple (Simplex m) n) :
    Preserves (mean n) (mean m) (affine v) :=
  fun _ w => affine_comp v w _

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
