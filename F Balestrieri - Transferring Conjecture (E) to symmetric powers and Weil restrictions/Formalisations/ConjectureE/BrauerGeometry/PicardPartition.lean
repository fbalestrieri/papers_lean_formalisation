import ConjectureE.BrauerGeometry.PicardAtlas

/-! # Smooth splittings of the additive cocycle -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

open Filter Topology

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ComplexPoints
open Jet.Analytification Lefschetz.Analytic Lefschetz.Cartan
open GeometricCohomology.Node.Cohomology

namespace Cover

variable {X : Scheme.{0}} {p : X ⟶ Spec CField}
    {a : SmoothAtlas p 2} {ι : Type} {U : ι → Set (Pt p)}
    {s : Set (Pt p)} {f : Pt p → ℂ}

theorem supported {χ : Pt p → ℝ} (hχ : SmoothScalar a χ) {t : Set (Pt p)}
    (hs : tsupport χ ⊆ t) (hf : SmoothOn a f (s ∩ t)) :
    SmoothOn a (fun x => χ x • f x) s := by
  intro x z hz h
  by_cases ht : a.chart x z ∈ t
  · exact (hχ x z hz).smul (hf x z hz ⟨h,ht⟩)
  have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => ht (hs h))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [((a.chart x).continuousAt hz).tendsto.eventually he] with y hy
  change χ (a.chart x y) • f (a.chart x y) = (0 : ℂ)
  rw [show χ (a.chart x y) = 0 from hy,zero_smul]

theorem partition_split [CompactSpace (Pt p)] [T2Space (Pt p)]
    (ha : CompatibleAtlas a) (ho : ∀ i, IsOpen (U i))
    {b : Pt p → ι} (hb : ∀ x, x ∈ U (b x)) (g : ι → ι → Pt p → ℂ)
    (hg : ∀ i j, Hol (arcs p) (g i j) (U i ∩ U j))
    (he : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      g i j x + g j k x = g i k x) :
    ∃ F : ι → Pt p → ℂ, (∀ i, SmoothOn a (F i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → g i j x = F i x - F j x := by
  obtain ⟨π,hπ⟩ := DeRham.partition a (fun x => ⟨U (b x),ho _⟩) hb
  let F (i : ι) (x : Pt p) := ∑ t ∈ π.indices, π.f t x • g i (b t) x
  refine ⟨F,?_,?_⟩
  · intro i x z hz hx
    apply ContDiffAt.sum
    intro t _
    exact supported (π.smooth t) (t := U (b t)) (hπ t)
      (smooth ha ((ho i).inter (ho _)) (hg i (b t))) x z hz hx
  intro i j x hi hj
  unfold F
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ t ∈ π.indices, π.f t x • g i j x := by rw [← Finset.sum_smul,π.total,one_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : π.f t x = 0
      · rw [h,zero_smul,zero_smul,zero_smul,sub_zero]
      have ht : x ∈ U (b t) := hπ t (subset_tsupport _ h)
      rw [← he i j _ x hi hj ht,smul_add,add_sub_cancel_right]

end Cover
end
end ConjectureE.BrauerGeometry.Surface
