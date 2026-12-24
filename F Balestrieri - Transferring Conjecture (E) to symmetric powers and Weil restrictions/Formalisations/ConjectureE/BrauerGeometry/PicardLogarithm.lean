import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import ConjectureE.BrauerGeometry.PicardCocycle
import ConjectureE.ComparisonTheory.GodementLocal

/-! # Integer corrections to discontinuous logarithms -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ComplexPoints
namespace ConjectureE.BrauerGeometry.Picard
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Complex
open GeometricCohomology.Godement
namespace Logarithm
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {M ι : Type} [TopologicalSpace M] {A : Arcs M}
    {x : M} {f g : M → ℂ}

abbrev periods (M : Type) [TopologicalSpace M] := System.constant M ℤ

abbrev tau : ℂ := 2 * Real.pi * Complex.I

def adjust (f : M → ℂ) (u : M → ℤ) := fun y => f y - (u y : ℂ) * tau

omit [TopologicalSpace M] in
theorem exp_adjust (f : M → ℂ) (u : M → ℤ) (y : M) : exp (adjust f u y) = exp (f y) := by
  rw [adjust,exp_sub,(exp_eq_one_iff.mpr ⟨u y,rfl⟩),div_one]

omit [TopologicalSpace M] in
theorem adjust_sub (f g : M → ℂ) (u v : M → ℤ) :
    adjust (f-g) (u-v) = adjust f u - adjust g v := by
  ext1 y
  simp only [adjust,Pi.sub_apply,Int.cast_sub,sub_mul]
  exact sub_sub_sub_comm ..

theorem correcting_log (f : M → ℂ) (h : ∀ᶠ y in 𝓝 x, HolAt A (fun z => exp (f z)) y) :
    ∃ u : M → ℤ, ∀ᶠ y in 𝓝 x, HolAt A (adjust f u) y := by
  let c := f x
  let a := fun y => exp (f y) / exp c
  have ha (y : M) (hy : HolAt A (fun z => exp (f z)) y) : HolAt A a y :=
    hy.div (holAt_const (exp c)) (exp_ne_zero _)
  let b := fun y => log (a y) + c
  have hb (y : M) : exp (f y) = exp (b y) := by
    rw [show b y = log (a y) + c from rfl,exp_add,
      exp_log (div_ne_zero (exp_ne_zero _) (exp_ne_zero _))]
    exact (div_mul_cancel₀ _ (exp_ne_zero _)).symm
  choose u hu using fun y => exp_eq_exp_iff_exists_int.mp (hb y)
  have he : adjust f u = b := by
    ext1 y
    exact sub_eq_iff_eq_add.mpr (hu y)
  have h₀ : a x ∈ slitPlane := by
    rw [show a x = 1 from div_self (exp_ne_zero (f x))]
    exact one_mem_slitPlane
  refine ⟨u,he.symm ▸ ?_⟩
  filter_upwards [h,(ha x h.self_of_nhds).cont (isOpen_slitPlane.mem_nhds h₀)] with y hy hy'
  exact HolAt.add ((mapAt_analytic (analyticAt_clog hy')).comp (ha y hy)) (holAt_const c)

theorem difference_constant {u v : M → ℤ}
    (hu : HolAt A (adjust f u) x) (hv : HolAt A (adjust f v) x) :
    u - v ∈ (periods M).regular x := by
  have hn : tau ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he : ((↑) : ℤ → ℂ) ∘ (u - v) = fun y => (adjust f v y - adjust f u y) / tau := by
    ext1 y
    rw [eq_div_iff hn]
    simp only [Function.comp_apply,Pi.sub_apply,Int.cast_sub,sub_mul,adjust]
    abel
  have h : ContinuousAt (u - v) x := by
    rw [isClosedEmbedding_intCast.isInducing.continuousAt_iff,he]
    exact (hv.cont.sub hu.cont).div_const _
  exact h ((isOpen_discrete ({(u - v) x} : Set ℤ)).mem_nhds (Set.mem_singleton _))

/-- The residue of the needed integral correction is unique. -/
def Correct (A : Arcs M) (f : M → ℂ) (x : M) (z : (periods M).shift.G x) :=
  ∃ u : M → ℤ, (periods M).residue x u = z ∧ HolAt A (adjust f u) x

theorem Correct.unique {v w : (periods M).shift.G x} (h : Correct A f x v) (k : Correct A f x w) :
    v = w := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨t,rfl,ht⟩ := k
  exact sub_eq_zero.mp ((map_sub ((periods M).residue x) u t).symm.trans
    ((System.residue_zero (A := periods M) x (u-t)).mpr (difference_constant hu ht)))

theorem Correct.sub {v w : (periods M).shift.G x} (h : Correct A f x v) (k : Correct A g x w) :
    Correct A (f - g) x (v - w) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨t,rfl,ht⟩ := k
  exact ⟨u-t,map_sub _ _ _,by rw [adjust_sub]; exact hu.sub ht⟩

theorem Correct.hol {u : M → ℤ} (h : Correct A f x ((periods M).residue x u)) :
    HolAt A (adjust f u) x := by
  obtain ⟨v,hv,ht⟩ := h
  rw [← sub_eq_zero,← map_sub,System.residue_zero] at hv
  have he : ∀ᶠ y in 𝓝 x, v y - u y = v x - u x := hv
  apply (ht.add (holAt_const (((v x - u x : ℤ) : ℂ) * tau))).congr
  filter_upwards [he] with y hy
  rw [← hy,Int.cast_sub,sub_mul,adjust,adjust]
  abel

theorem regular_of_correct {v : (periods M).shift.Raw}
    (h : ∀ᶠ y in 𝓝 x, HolAt A (fun z => exp (f z)) y)
    (e : ∀ᶠ y in 𝓝 x, Correct A f y (v y)) :
    v ∈ (periods M).shift.regular x := by
  obtain ⟨u,hu⟩ := correcting_log f h
  refine ⟨u,?_⟩
  filter_upwards [hu,e] with y hy ey
  exact Correct.unique ⟨u,rfl,hy⟩ ey

end
end Logarithm
end ConjectureE.BrauerGeometry.Picard
