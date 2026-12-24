import ConjectureE.BrauerGeometry.PicardDefect
import ConjectureE.BrauerGeometry.PicardPartition

/-! # Splitting additive holomorphic cocycles by the real decomposition -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "J" => Complex.I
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

open Operator

def correction (f g : Form a ⊤ 0) : Pt p → ℂ :=
  fun x => (DeRham.value f x : ℂ) - J * (DeRham.value g x : ℂ)

theorem correction_smooth (f g : Form a ⊤ 0) (x : Pt p) {z : V}
    (hz : z ∈ (a.chart x).source) :
    ContDiffAt ℝ ∞ (correction f g ∘ a.chart x) z := by
  have H (v : Form a ⊤ 0) : ContDiffAt ℝ ∞
      (fun t => (DeRham.value v (a.chart x t) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (smooth_value v hz trivial)
  exact (H f).sub (contDiffAt_const.mul (H g))

theorem correction_defect {w : Form a ⊤ 2} (h : Structure a w)
    (f g : Form a ⊤ 0) (x : Pt p) {z : V} (hz : z ∈ (a.chart x).source) :
    a.inChart (h.pair f g).val x z = defect (correction f g ∘ a.chart x) z := by
  have hr : Operator.realPart (correction f g ∘ a.chart x) = DeRham.value f ∘ a.chart x := by
    funext y
    simp [Operator.realPart,correction]
  have hi : negImag (correction f g ∘ a.chart x) = DeRham.value g ∘ a.chart x := by
    funext y
    simp [negImag,correction]
  change a.inChart (d a ⊤ 0 f).val x z +
    a.inChart ((h.spin 1).act (d a ⊤ 0 g)).val x z = _
  rw [h.spin_chart _ hz,d_chart f hz trivial,d_chart g hz trivial,
    inChart_zero_form,inChart_zero_form,defect,hr,hi]
  rfl

theorem Potentials.adjusted {w : Form a ⊤ 2} (h : Structure a w)
    (P : Potentials a U) {f g : Form a ⊤ 0} (e : P.form = h.pair f g)
    (i : ι) : Hol (arcs p) (P.F i - correction f g) (U i) := by
  apply Cover.hol P.compatible (P.opened i)
  intro x z hz hx
  have h₁ := (P.smooth i x z hz hx).differentiableAt (by simp)
  have h₂ := (correction_smooth f g x hz).differentiableAt (by simp)
  apply Operator.complex (h₁.sub h₂)
  rw [Operator.difference h₁ h₂,← correction_defect h f g x hz,← e]
  apply sub_eq_zero.mpr
  exact (P.agree hz hx (P.subset x ((a.chart x).map_source hz))).trans
    (P.raw_chart hz).symm

theorem solve (H : Decomposition) [CompactSpace (Pt p)] [T2Space (Pt p)]
    {w : Form a ⊤ 2} (h : Structure a w) (ha : CompatibleAtlas a)
    (h₁ : Subsingleton (Singular (points p) ℝ 1))
    (ho : ∀ i, IsOpen (U i)) {b : Pt p → ι} (hb : ∀ x, x ∈ U (b x))
    (hs : ∀ x, (a.chart x).target ⊆ U (b x))
    (g : ι → ι → Pt p → ℂ) (hg : ∀ i j, Hol (arcs p) (g i j) (U i ∩ U j))
    (he : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      g i j x + g j k x = g i k x) :
    ∃ f : ι → Pt p → ℂ, (∀ i, Hol (arcs p) (f i) (U i)) ∧
        ∀ i j x, x ∈ U i → x ∈ U j → g i j x = f i x - f j x := by
  obtain ⟨F,hF,hgF⟩ := partition_split ha ho hb g hg he
  let P : Potentials a U := ⟨ha,ho,b,hs,F,hF,
    fun i j => (hg i j).congr ((ho i).inter (ho j)) (fun x hx => hgF i j x hx.1 hx.2)⟩
  obtain ⟨r,t,e⟩ := H h h₁ P.form P.local_pair
  refine ⟨fun i => F i - correction r t,fun i => P.adjusted h e i,?_⟩
  intro i j x hi hj
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  exact hgF _ _ _ hi hj

end Cover

/-- On a projective surface with zero first real Betti number, gradient
decomposition suffices to split every finite holomorphic additive cocycle. -/
theorem cocycle_zero_of_decomposition (H : Decomposition)
    {X : Scheme.{0}} (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 2 p]
    (hp : Variety p) (h₁ : Subsingleton (Singular (points p) ℝ 1)) : Picard.CocycleZero p := by
  obtain ⟨_,j,hj,h⟩ := hp.projective
  haveI := compact j h
  haveI := hausdorff j h
  intro ι _ U ho hc g hg he
  choose b hb using hc
  obtain ⟨a,ha,hs⟩ := Cover.subordinate ho hb
  obtain ⟨w,hw⟩ := Cover.kahler hp ha
  exact Cover.solve H hw ha h₁ ho hb hs g hg he

end
end ConjectureE.BrauerGeometry.Surface
