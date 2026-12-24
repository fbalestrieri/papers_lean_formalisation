import ConjectureE.GeometricCohomology.DeRham.Contraction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The homotopy formula for closed differential forms -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

open Set MeasureTheory Metric
namespace Tube

variable [FiniteDimensional ℝ E] {S : Set E} {t : ℝ} {w : ℝ × E → F}

open ContinuousAlternatingMap
variable {v : ℝ × E → Alt (ℝ × E) (n+1)}

def primitive (v : ℝ × E → Alt (ℝ × E) (n+1)) : E → Alt E n :=
  integral (contract E n ∘ v)

theorem contract_along (hv : Along S v) : Along S (contract E n ∘ v) :=
  fun _ ht _ hz => (contract E n).contDiff.contDiffAt.comp _ (hv _ ht _ hz)

theorem primitive_smooth (hv : Along S v) (ho : IsOpen S) (hz : z ∈ S) :
    ContDiffAt ℝ ∞ (primitive v) z :=
  (contract_along hv).smooth ho hz

theorem primitive_derivative (hv : Along S v) (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ S)
    (hc : extDeriv v (t,z) = 0) :
    HasDerivAt (fun u => trace E (n+1) (v (u,z)))
      (alternatizeUncurryFin (spatial (contract E n ∘ v) (t,z))) t := by
  have hd := ((hv _ ht _ hz).differentiableAt (by simp)).hasFDerivAt
  have h := (trace E (n+1)).hasFDerivAt.comp_hasDerivAt t
    (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)))
  rw [spatial,((contract E n).hasFDerivAt.comp _ hd).fderiv]
  have he := split (fderiv ℝ v (t,z))
  rw [← extDeriv,hc,_root_.map_zero] at he
  convert h using 1
  exact (sub_eq_zero.mp he.symm).symm

theorem primitive_d (hv : Along S v) (ho : IsOpen S) (hz : z ∈ S)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, extDeriv v (t,z) = 0) :
    extDeriv (primitive v) z = trace E (n+1) (v (1,z)) - trace E (n+1) (v (0,z)) := by
  let L : (E →L[ℝ] Alt E n) →L[ℝ] Alt E (n+1) :=
    alternatizeUncurryFinCLM ℝ E ℝ
  have ht := (contract_along hv).dx.time hz
  change L (fderiv ℝ (integral (contract E n ∘ v)) z) = _
  rw [((contract_along hv).derivative ho hz).fderiv,integral,
    ← L.intervalIntegral_comp_comm ht.intervalIntegrable]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => trace E (n+1) (v (t,z)))
  · rw [uIcc_of_le zero_le_one]
    exact fun _ h => primitive_derivative hv h hz (hc _ h)
  exact (L.continuous.comp_continuousOn ht).intervalIntegrable

end Tube
end DeRham

end
end ConjectureE.GeometricCohomology
