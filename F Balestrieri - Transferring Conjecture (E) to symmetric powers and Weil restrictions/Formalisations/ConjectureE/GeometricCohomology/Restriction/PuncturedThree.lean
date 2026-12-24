import ConjectureE.GeometricCohomology.Restriction.Suspension
import ConjectureE.GeometricCohomology.PuncturedGenerator

/-! # Cohomology of punctured three-space -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

open Node.Excision.Sphere

theorem first_zero (K : Type) [Field K] (n : ℕ) :
    Subsingleton (Singular (space first) K (n+1)) := by
  let q : Cover first (half ∅ 0 1) (half ∅ 0 (-1)) ∅ := by
    have e : first = wider ∅ 0 := by ext v; simp [first,wider]
    rw [e]
    exact half_cover isOpen_empty 0
  haveI : ContractibleSpace (half ∅ 0 1) :=
    half_contractible one_ne_zero (fun _ hv => False.elim hv)
  haveI : ContractibleSpace (half ∅ 0 (-1)) :=
    half_contractible (by norm_num) (fun _ hv => False.elim hv)
  have h (x : Singular (space first) K (n+1)) : x = 0 := by
    obtain ⟨u,rfl⟩ := (boundaries _ _ _).mkQ_surjective x
    have hu : deriv u.val = 0 := u.property
    obtain ⟨a,ha⟩ := local_primitive (incl q.i) hu
    obtain ⟨b,hb⟩ := local_primitive (incl q.f) hu
    apply (cls_zero u).mpr
    refine q.square.global_primitive q.comm hu ha hb ?_
    apply simplex_ext (P := Sing (space (∅ : Set Sphere.E)))
    intro σ
    exact False.elim (morph σ (ULift.up (vertices n 0))).property
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem punctured_low (K : Type) [Field K] :
    Subsingleton (Singular (space punctured) K 1) := by
  haveI := punctured_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := punctured_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  haveI := axial_connected
  let q := half_cover axial_open 2
  exact q.square.one_zero q.comm K

theorem punctured_high (K : Type) [Field K] (n : ℕ) :
    Subsingleton (Singular (space punctured) K (n+3)) := by
  haveI := punctured_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := punctured_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  haveI := axial_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := axial_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  haveI := first_zero K n
  exact ((suspension (half_cover first_open 1) K n).trans
    (suspension (half_cover axial_open 2) K (n+1))).surjective.subsingleton

theorem punctured_middle (K : Type) [Field K] :
    Nonempty (Singular (space punctured) K 2 ≃ₗ[K] K) := by
  obtain ⟨z,hz⟩ := punctured_fundamental
  exact ⟨LinearEquiv.ofBijective _ (hz K)⟩

theorem restrict_bijective (i : Y ⟶ X) (r : X ⟶ Y)
    (h : TopCat.Homotopy (i ≫ r) (𝟙 Y)) (h' : TopCat.Homotopy (r ≫ i) (𝟙 X))
    (K : Type) [Field K] (n : ℕ) : Function.Bijective (restrict i K n) := by
  have hi (x : Singular X K n) : restrict r K n (restrict i K n x) = x := by
    rw [← restrict_comp,restrict_homotopy h',restrict_id]
  have hr (x : Singular Y K n) : restrict i K n (restrict r K n x) = x := by
    rw [← restrict_comp,restrict_homotopy h,restrict_id]
  exact ⟨Function.LeftInverse.injective hi,Function.RightInverse.surjective hr⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
