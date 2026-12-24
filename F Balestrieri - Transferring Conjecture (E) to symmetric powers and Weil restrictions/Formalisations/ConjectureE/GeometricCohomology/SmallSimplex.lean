import ConjectureE.GeometricCohomology.SingularSubdivision

/-! # Eventual vanishing on each simplex after subdivision -/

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

variable {𝒰 : Set (Set X)}

/-- Smallness with respect to a cover is containment in a single member. -/
def Small (𝒰 : Set (Set X)) (σ : (Sing X) _⦋n⦌) : Prop :=
  ∃ S ∈ 𝒰, ∀ t : Simplex n, morph σ (ULift.up t) ∈ S

def Negligible (𝒰 : Set (Set X)) (u : SC X K n) : Prop :=
  ∀ σ, Small 𝒰 σ → u (simplex (Sing X) σ) = 0

def Covers (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ∀ x : X, ∃ U ∈ 𝒰, x ∈ U

theorem Small.subsimplex {σ : (Sing X) _⦋m⦌} (h : Small 𝒰 σ) (v : Tuple (Simplex m) n) :
    Small 𝒰 (sub σ v) := by
  obtain ⟨S,hS,ht⟩ := h
  exact ⟨S,hS,fun t => ht (affine v t)⟩

theorem Negligible.zero_form {u : SC X K n} (hu : Negligible 𝒰 u)
    {σ : (Sing X) _⦋m⦌} (h : Small 𝒰 σ) : localForm σ K n u = 0 :=
  funext fun v => hu _ (h.subsimplex v)

theorem Negligible.sd {u : SC X K n} (hu : Negligible 𝒰 u) :
    Negligible 𝒰 (subdivide u) := by
  intro σ h
  rw [subdivide_apply,hu.zero_form h,map_zero]
  rfl

theorem Negligible.prism {u : SC X K (n+1)} (hu : Negligible 𝒰 u) :
    Negligible 𝒰 (homotopy u) := by
  intro σ h
  rw [homotopy_apply,hu.zero_form h,map_zero]
  rfl

theorem Negligible.iterations {u : SC X K n} (hu : Negligible 𝒰 u) (k : ℕ) :
    Negligible 𝒰 (subdivide^[k] u) := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.sd

theorem Covers.mesh (h : Covers 𝒰) (σ : (Sing X) _⦋m⦌) :
    ∃ r : ℝ, 0 < r ∧ ∀ n (v : Tuple (Simplex m) n), Diameter v r → Small 𝒰 (sub σ v) := by
  let f : Simplex m → X := fun s => morph σ (ULift.up s)
  have hc : Continuous f := (morph σ).hom.continuous.comp continuous_uliftUp
  let W : 𝒰 → Set (Simplex m) := fun U => f ⁻¹' U.val
  have hw : Set.univ ⊆ ⋃ U, W U := by
    intro t _
    obtain ⟨U,hU,ht⟩ := h.2 (f t)
    exact Set.mem_iUnion.mpr ⟨⟨U,hU⟩,ht⟩
  obtain ⟨r,hr,hb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := W) (fun U => (h.1 U U.property).preimage hc) hw
  refine ⟨r / 2,half_pos hr,?_⟩
  intro n v hv
  obtain ⟨U,hU⟩ := hb (v 0) trivial
  refine ⟨U,U.property,fun t => hU ?_⟩
  rw [mem_ball]
  exact (mem_closedBall.mp (affine_ball (v := v) (a := v 0)
    (fun i => hv i 0) t)).trans_lt (half_lt_self hr)

theorem simplex_diameter (v : Tuple (Simplex m) n) : Diameter v 2 := by
  intro i j
  simpa only [affine_id] using affine_diameter (vertices_diameter m) (v i) (v j)

/-- Eventually the iterates vanish on every affine sub-simplex of a
fixed simplex. The mesh bound is uniform on the whole simplex. -/
theorem Negligible.eventual (h : Covers 𝒰) {u : SC X K n} (hu : Negligible 𝒰 u)
    (σ : (Sing X) _⦋m⦌) :
    ∀ᶠ k : ℕ in atTop, localForm σ K n (subdivide^[k] u) = 0 := by
  obtain ⟨r,hr,hm⟩ := h.mesh σ
  have ht : Tendsto (fun k : ℕ => ratio n ^ k * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (ratio_nonneg n) (ratio_lt n)).mul_const 2
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  rw [form_iterate]
  ext v
  refine (mean_contracts m).iterations _ (by norm_num : (0 : ℝ) ≤ 2) k ?_ v
    (simplex_diameter v)
  intro w hw
  exact hu _ (hm n w (fun i j => (hw i j).trans (le_of_lt hk)))

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
