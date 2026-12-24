import ConjectureE.GeometricCohomology.Restriction.UpperCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Regular points of the exhaustion -/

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

open Filter Topology
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    {F : X → ℝ} {x : X}

theorem regular_chart {f : M → ℝ} (hc : ContDiffAt ℝ 2 f 0)
    (hr : fderiv ℝ f 0 ≠ 0) :
    ∃ (e : OpenPartialHomeomorph M M) (v : M), 0 ∈ e.source ∧ e 0 = 0 ∧
      fderiv ℝ f 0 v = 1 ∧ ∀ᶠ p in 𝓝 (0 : M), f (e p) = f 0 + fderiv ℝ f 0 p := by
  let L := fderiv ℝ f 0
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hr (ContinuousLinearMap.ext h)
  let v := (L w)⁻¹ • w
  have hv : L v = 1 := by rw [show v = _ from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  let g (p : M) := p + (f p - f 0 - L p) • v
  have hg : HasStrictFDerivAt g (ContinuousLinearEquiv.refl ℝ M).toContinuousLinearMap 0 := by
    have H := (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : M)).add
      ((((hc.hasStrictFDerivAt (by decide)).sub_const (f 0)).sub L.hasStrictFDerivAt).smul_const v)
    simpa [L] using H
  let e := hg.toOpenPartialHomeomorph g
  have hm : 0 ∈ e.source := hg.mem_toOpenPartialHomeomorph_source
  have he : e 0 = 0 := by change g 0 = _; simp [g]
  have hi : 0 ∈ e.target := he ▸ e.map_source hm
  refine ⟨e.symm,v,hi,by simpa only [he] using e.left_inv hm,hv,?_⟩
  filter_upwards [e.open_target.mem_nhds hi] with p hp
  have h : g (e.symm p) = p := e.right_inv hp
  have h' := congrArg L h
  simp only [g,map_add,map_smul,hv,smul_eq_mul,mul_one] at h'
  change f (e.symm p) = f 0 + L p
  linarith

theorem upper_regular (ha : IsOpen A) (hx : x ∈ A)
    (e : OpenPartialHomeomorph M X) (h : 0 ∈ e.source) (he : e 0 = x)
    (hc : ContDiffAt ℝ 2 (F ∘ e) 0) (hr : fderiv ℝ (F ∘ e) 0 ≠ 0) :
    UpperAt A F K x := by
  obtain ⟨q,v,hq,h₀,hv,H⟩ := regular_chart hc hr
  refine upper_chart ha hx (q.trans e) ⟨hq,show q 0 ∈ e.source by rw [h₀]; exact h⟩
    (show e (q 0) = _ by rw [h₀,he]) (SmallUpper.linear _ v hv ?_ _)
  change ∀ᶠ p in 𝓝 (0 : M), (F ∘ e) (q p) = (F ∘ e) (q 0) + _
  rw [h₀]
  exact H

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
