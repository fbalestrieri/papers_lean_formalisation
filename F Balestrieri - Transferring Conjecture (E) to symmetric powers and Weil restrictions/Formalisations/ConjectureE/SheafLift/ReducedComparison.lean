import ConjectureE.SheafLift.ReducedRepresentatives

/-! # Comparing bounded lifts on étale overlaps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}
local notation "G" => multiplicativeGroup X

variable {m : ℕ} {k : Type} [Field k] (p : X ⟶ space k) [Smooth p]

theorem compare_roots {D : Type} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    {a b c d : D} (ha : PowerFree.Bounded m a) (hb : PowerFree.Bounded m b)
    (hc : c ≠ 0) (hd : d ≠ 0) (u : Dˣ)
    (h : a * c ^ (m+1) = b * u.val * d ^ (m+1)) :
    ∃ v : Dˣ, c = v.val * d := by
  let F := FractionRing D
  let i := algebraMap D F
  have hi := IsFractionRing.injective D F
  have hd' : i d ≠ 0 := (map_ne_zero_iff i hi).mpr hd
  let w := Units.mk0 (i c / i d) (div_ne_zero ((map_ne_zero_iff i hi).mpr hc) hd')
  have e : i a * w.val ^ (m+1) = i b * i u.val := by
    change i a * (i c / i d) ^ (m+1) = _
    rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ hd')]
    simpa only [map_mul,map_pow] using congrArg i h
  obtain ⟨v,hv⟩ := ha.unit hb w u e
  refine ⟨v,hi ?_⟩
  rw [map_mul,hv]
  exact ((div_eq_iff hd').mp rfl)

include p in
theorem Reduced.compare [IsIntegral U.left] [IsAffine U.left]
    {c y z : Sec (one G) U} (hy : Reduced m c y) (hz : Reduced m c z)
    (gy : gen (one G) U y = 0) (gz : gen (one G) U z = 0)
    (x : Sec (mid G) U) (hx : atTest (step G) U x = y - z) :
    ∃ t : Sec (mid G) U, atTest (step G) U t = y - z ∧ gen (mid G) U t = 0 := by
  obtain ⟨s,a,hs,ha,esa⟩ := hy
  obtain ⟨t,b,ht,hb,etb⟩ := hz
  have he : atTest (step G) U (s - t - (m+1) • x) = 0 := by
    rw [map_sub,map_sub,map_nsmul,hs,ht,hx,smul_sub]
    abel
  obtain ⟨u,hu⟩ := as_unit he
  obtain ⟨f,g,hf,hg,hx'⟩ := unit_fraction (x := x)
    (by rw [hx,map_sub,gy,gz,sub_self])
  have ha0 := power_free_ne_zero ha
  have hb0 := power_free_ne_zero hb
  have h := congrArg (gen (mid G) U) hu
  rw [← log_unit,map_sub,map_sub,esa,etb,map_nsmul,hx',smul_sub] at h
  have eq : a * g ^ (m+1) = b * u.val * f ^ (m+1) := by
    apply log_injective (U := U) (mul_ne_zero ha0 (pow_ne_zero _ hg))
      (mul_ne_zero (mul_ne_zero hb0 u.ne_zero) (pow_ne_zero _ hf))
    rw [log_mul ha0 (pow_ne_zero _ hg),log_mul (mul_ne_zero hb0 u.ne_zero)
      (pow_ne_zero _ hf),log_mul hb0 u.ne_zero,log_pow hg,log_pow hf,h]
    abel
  haveI := normal p U
  obtain ⟨v,hv⟩ := compare_roots ha hb hg hf u eq
  refine ⟨x + UnitChart.unit _ v,by rw [map_add,hx,unit_step,add_zero],?_⟩
  rw [map_add,hx',hv,log_mul v.ne_zero hf,log_unit]
  abel
end
end ConjectureE.SheafLift.Support
