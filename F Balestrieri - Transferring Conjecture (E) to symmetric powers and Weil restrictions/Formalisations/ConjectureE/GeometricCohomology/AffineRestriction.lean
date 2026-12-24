import ConjectureE.GeometricCohomology.BarycentreMesh

/-! # Affine restrictions of singular simplices and cochains -/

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

abbrev morph (σ : (Sing X) _⦋n⦌) : Domain n ⟶ X := σ.down

/-- Pull a singular simplex back along the affine map specified by a tuple. -/
def sub (σ : (Sing X) _⦋m⦌) (v : Tuple (Simplex m) n) : (Sing X) _⦋n⦌ :=
  ULift.up (TopCat.ofHom ⟨fun x : Domain n => (morph σ) (ULift.up (affine v x.down)),
    (morph σ).hom.continuous.comp
      (continuous_uliftUp.comp ((affine_continuous v).comp continuous_uliftDown))⟩)

theorem sub_ext {σ τ : (Sing X) _⦋n⦌} (h : ∀ t : Simplex n,
    (morph σ) (ULift.up t) = (morph τ) (ULift.up t)) : σ = τ := by
  apply ULift.ext
  apply TopCat.ext
  intro t
  exact h t.down

theorem sub_apply (σ : (Sing X) _⦋m⦌) (v : Tuple (Simplex m) n) (t : Simplex n) :
    (morph (sub σ v)) (ULift.up t) = (morph σ) (ULift.up (affine v t)) := rfl

theorem sub_vertices (σ : (Sing X) _⦋n⦌) : sub σ (vertices n) = σ := by
  apply sub_ext
  intro t
  rw [sub_apply,affine_id]

theorem sub_sub (σ : (Sing X) _⦋m⦌) (v : Tuple (Simplex m) n)
    (w : Tuple (Simplex n) k) : sub (sub σ v) w = sub σ (affine v ∘ w) := by
  apply sub_ext
  intro t
  rw [sub_apply,sub_apply,sub_apply,affine_comp]

theorem sub_face (σ : (Sing X) _⦋m⦌) (v : Tuple (Simplex m) (n+1)) (i : Fin (n+2)) :
    (Sing X).δ i (sub σ v) = sub σ (face v i) := by
  apply sub_ext
  intro t
  change (morph σ) (ULift.up (affine v (stdSimplex.map i.succAbove t))) = _
  rw [affine_face,sub_apply]

/-- Restrict a singular cochain to all affine simplices in the domain of σ. -/
def localForm (σ : (Sing X) _⦋m⦌) (K : Type) [CommRing K] (n : ℕ) :
    Cochain (chains X) K n →+ Form (Simplex m) K n where
  toFun u v := u (simplex (Sing X) (sub σ v))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem localForm_sub (σ : (Sing X) _⦋m⦌) (v : Tuple (Simplex m) k)
    (u : Cochain (chains X) K n) :
    localForm (sub σ v) K n u = pre (affine v) K n (localForm σ K n u) := by
  ext w
  change u (simplex (Sing X) (sub (sub σ v) w)) = _
  rw [sub_sub]
  rfl

theorem localForm_d (σ : (Sing X) _⦋m⦌) (u : Cochain (chains X) K n) :
    localForm σ K (n+1) (Cohomology.d (chains X) K n (n+1) u) =
      d (Simplex m) K n (localForm σ K n u) := by
  ext v
  change Cohomology.d (integral (Sing X)) K n (n+1) u (simplex (Sing X) (sub σ v)) = _
  rw [d_simplex,d_apply]
  simp only [sub_face]
  rfl

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
