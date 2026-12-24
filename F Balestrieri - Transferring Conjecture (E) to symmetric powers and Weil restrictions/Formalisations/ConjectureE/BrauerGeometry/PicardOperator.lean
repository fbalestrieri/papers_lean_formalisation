import ConjectureE.BrauerGeometry.PicardArc

/-! # The real Cauchy–Riemann obstruction as a one-form -/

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
namespace Operator

variable {f g : (V) → ℂ} {z : V}

def gradient (f : (V) → ℝ) : (V) → A 1 :=
  extDeriv (fun z => scalar (V) (f z))

theorem gradient_apply (f : (V) → ℝ) (z u : V) :
    gradient f z ![u] = fderiv ℝ f z u := by
  change extDeriv (fun t => ContinuousAlternatingMap.constOfIsEmpty ℝ (V) (Fin 0) (f t)) z
    ![u] = _
  rw [extDeriv_constOfIsEmpty]
  rfl

theorem gradient_pair {f : (V) → ℝ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (gradient f) z ∧ extDeriv (gradient f) z = 0 := by
  have H := ((scalar (V)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    (n := ∞)).contDiffAt.comp z h
  exact ⟨smooth_ext H,extDeriv_extDeriv_apply H smooth_two⟩

abbrev realPart (f : (V) → ℂ) := Complex.reCLM ∘ f
abbrev negImag (f : (V) → ℂ) := (-Complex.imCLM) ∘ f

theorem real_smooth (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (realPart f) z :=
  (Complex.reCLM.contDiff (n := ∞)).contDiffAt.comp z h

theorem imag_smooth (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (negImag f) z :=
  ((-Complex.imCLM).contDiff (n := ∞)).contDiffAt.comp z h

def defect (f : (V) → ℂ) (z : V) : A 1 :=
  gradient (realPart f) z + twist 1 (gradient (negImag f) z)

theorem smooth (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (defect f) z :=
  (gradient_pair (real_smooth h)).1.add
    (((twist 1).contDiff (n := ∞)).contDiffAt.comp z (gradient_pair (imag_smooth h)).1)

theorem eval (h : DifferentiableAt ℝ f z) (u : V) :
    defect f z ![u] = (fderiv ℝ f z u).re - (fderiv ℝ f z (J • u)).im := by
  change gradient (realPart f) z ![u] + twist 1 (gradient (negImag f) z) ![u] = _
  rw [twist_one,gradient_apply,gradient_apply,realPart,negImag,
    (Complex.reCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv,
    ((-Complex.imCLM).hasFDerivAt.comp z h.hasFDerivAt).fderiv,sub_eq_add_neg]
  rfl

theorem one_ext {u v : A 1} (he : ∀ t : V, u ![t] = v ![t]) : u = v := by
  apply ContinuousAlternatingMap.ext
  intro t
  obtain ⟨y,rfl⟩ : ∃ y, t = ![y] := ⟨t 0,by funext i; fin_cases i; rfl⟩
  exact he y

theorem vanishes (h : DifferentiableAt ℂ f z) : defect f z = 0 := by
  apply one_ext
  intro u
  rw [eval (h.restrictScalars ℝ),h.fderiv_restrictScalars ℝ]
  simp [smul_eq_mul]

theorem complex (h : DifferentiableAt ℝ f z) (he : defect f z = 0) :
    DifferentiableAt ℂ f z := by
  apply Limits.differentiate_complex h.hasFDerivAt
  have H (u : V) : (fderiv ℝ f z u).re = (fderiv ℝ f z (J • u)).im := by
    apply sub_eq_zero.mp
    rw [← eval h,he]
    rfl
  intro u
  apply Complex.ext
  · rw [H,J_sq,map_neg,smul_eq_mul,Complex.I_mul_re,Complex.neg_im]
  · rw [smul_eq_mul,Complex.I_mul_im,← H]

theorem difference (h : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    defect (f - g) z = defect f z - defect g z := by
  apply one_ext
  intro u
  change _ = defect f z ![u] - defect g z ![u]
  rw [eval (h.sub hg),eval h,eval hg,fderiv_sub h hg]
  simp only [ContinuousLinearMap.sub_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem congr (e : f =ᶠ[𝓝 z] g) : defect f z = defect g z := by
  apply one_ext
  intro u
  have h (L : ℂ →L[ℝ] ℝ) : fderiv ℝ (L ∘ f) z = fderiv ℝ (L ∘ g) z :=
    (e.fun_comp L).fderiv_eq
  unfold defect
  simp only [ContinuousAlternatingMap.add_apply,twist_one,gradient_apply,realPart,negImag,h]

theorem comp {c : (V) → (V)} (h : DifferentiableAt ℝ f (c z))
    (hc : DifferentiableAt ℂ c z) :
    defect (f ∘ c) z = (defect f (c z)).compContinuousLinearMap (fderiv ℝ c z) := by
  apply one_ext
  intro u
  have he : fderiv ℝ c z ∘ ![u] = ![fderiv ℝ c z u] := by
    funext i; fin_cases i; rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,he,
    eval (h.comp z (hc.restrictScalars ℝ)),eval h,fderiv_comp _ h (hc.restrictScalars ℝ),
    hc.fderiv_restrictScalars ℝ]
  simp

end Operator
end
end ConjectureE.BrauerGeometry.Surface
