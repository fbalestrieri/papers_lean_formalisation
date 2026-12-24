import ConjectureE.GeometricCohomology.AffineRestriction

/-! # Barycentric subdivision of actual singular cochains -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [CommRing K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

open Metric Filter
open scoped Topology
variable {r : ℝ} {m k : ℕ}

open Cohomology
variable {X Y : TopCat.{0}}

abbrev SC (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) := Cochain (chains X) K n

abbrev deriv (u : SC X K n) : SC X K (n+1) := Cohomology.d (chains X) K n (n+1) u

theorem form_value (σ : (Sing X) _⦋n⦌) (u : SC X K n) :
    localForm σ K n u (vertices n) = u (simplex (Sing X) σ) := by
  change u (simplex (Sing X) (sub σ (vertices n))) = _
  rw [sub_vertices]

theorem form_ext {u v : SC X K n}
    (h : ∀ σ : (Sing X) _⦋n⦌, localForm σ K n u = localForm σ K n v) :
    u = v := by
  apply simplex_ext (P := Sing X)
  intro σ
  exact (form_value σ u).symm.trans ((congrFun (h σ) _).trans (form_value σ v))

/-- Pull a cochain back along the barycentric subdivision chain map. -/
def subdivide (u : SC X K n) : SC X K n :=
  assign (Sing X) (fun σ => sd (mean n) K n (localForm σ K n u) (vertices n))

theorem subdivide_apply (u : SC X K n) (σ : (Sing X) _⦋n⦌) :
    subdivide u (simplex (Sing X) σ) =
      sd (mean n) K n (localForm σ K n u) (vertices n) :=
  assign_simplex _ _ _

theorem form_subdivide (u : SC X K n) (σ : (Sing X) _⦋m⦌) :
    localForm σ K n (subdivide u) = sd (mean m) K n (localForm σ K n u) := by
  ext v
  change subdivide u (simplex (Sing X) (sub σ v)) = _
  rw [subdivide_apply,localForm_sub,(affine_preserves v).sd_pre,pre_apply]
  exact congrArg _ (show affine v ∘ vertices n = v from funext (affine_vertex v))

theorem form_iterate (u : SC X K n) (σ : (Sing X) _⦋m⦌) (k : ℕ) :
    localForm σ K n (subdivide^[k] u) = (sd (mean m) K n)^[k] (localForm σ K n u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',form_subdivide,ih]

theorem deriv_subdivide (u : SC X K n) : deriv (subdivide u) = subdivide (deriv u) := by
  apply form_ext
  intro σ
  rw [deriv,deriv,localForm_d,form_subdivide,form_subdivide,localForm_d,sd_d]

/-- The natural homotopy operator between the subdivision and the identity. -/
def homotopy (u : SC X K (n+1)) : SC X K n :=
  assign (Sing X) (fun σ => prism (mean n) K n (localForm σ K (n+1) u) (vertices n))

theorem homotopy_apply (u : SC X K (n+1)) (σ : (Sing X) _⦋n⦌) :
    homotopy u (simplex (Sing X) σ) =
      prism (mean n) K n (localForm σ K (n+1) u) (vertices n) :=
  assign_simplex _ _ _

theorem form_homotopy (u : SC X K (n+1)) (σ : (Sing X) _⦋m⦌) :
    localForm σ K n (homotopy u) = prism (mean m) K n (localForm σ K (n+1) u) := by
  ext v
  change homotopy u (simplex (Sing X) (sub σ v)) = _
  rw [homotopy_apply,localForm_sub,(affine_preserves v).prism_pre,pre_apply]
  exact congrArg _ (show affine v ∘ vertices n = v from funext (affine_vertex v))

theorem deriv_homotopy (u : SC X K (n+1)) :
    deriv (homotopy u) = subdivide u - u - homotopy (deriv u) := by
  apply form_ext
  intro σ
  rw [deriv,deriv,localForm_d,form_homotopy,map_sub,map_sub,form_subdivide,
    form_homotopy,localForm_d,prism_d]
  abel

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
