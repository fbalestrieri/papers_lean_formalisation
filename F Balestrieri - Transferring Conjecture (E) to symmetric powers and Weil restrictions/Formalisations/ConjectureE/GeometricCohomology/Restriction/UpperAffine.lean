import ConjectureE.GeometricCohomology.Restriction.PositiveAxes
import ConjectureE.GeometricCohomology.Restriction.LeviNorm
import ConjectureE.GeometricCohomology.Restriction.RegularChart

/-! # Upper-level cohomology in affine charts -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

open Support
variable {P Q R : Set X}

open Filter Topology
open scoped RealInnerProductSpace
variable {M V : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedSpace ℝ M]
    [IsScalarTower ℝ ℂ M] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [InnerProductSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {g : M → V} [FiniteDimensional ℝ M] {x : X} {F : X → ℝ}

theorem upper_affine (ha : IsOpen A) (hx : x ∈ A)
    (e : OpenPartialHomeomorph M X) (h : 0 ∈ e.source) (he : e 0 = x)
    (hd : 6 ≤ Module.finrank ℝ M)
    (hc : ContDiffAt ℂ 2 g 0) (hi : Function.Injective (fderiv ℂ g 0))
    (hf : F ∘ e = fun v => ‖g v‖ ^ 2) :
    UpperAt A F K x := by
  have H : ContDiffAt ℝ 2 (F ∘ e) 0 := hf.symm ▸ (hc.restrict_scalars ℝ).norm_sq ℝ
  by_cases hr : fderiv ℝ (F ∘ e) 0 = 0
  · let J := (Complex.I • LinearMap.id (M := M) (R := ℂ)).restrictScalars ℝ
    let Q := Hess (F ∘ e) 0
    have hp : ∀ v, v ≠ 0 → 0 < Q v v + Q (J v) (J v) := by
      unfold Q
      rw [hf]
      exact levi_norm hc hi
    obtain ⟨N,q,hq⟩ := positive_axes Q J hp hd
    let d := q.toHomeomorph.toOpenPartialHomeomorph
    have h₀ : d 0 = 0 := map_zero q
    refine upper_chart ha hx (d.trans e)
      ⟨Set.mem_univ _,show d 0 ∈ e.source by rw [h₀]; exact h⟩
      (show e (d 0) = _ by rw [h₀,he]) ?_
    exact SmallUpper.hessian q H hr hq K
  haveI := FiniteDimensional.complete ℝ M
  exact upper_regular ha hx e h he H hr

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
