import ConjectureEGeometry.ChowRamifiedCurve
import ConjectureEGeometry.ChowFiniteEtaleFibre

/-! # Length-weighted pullback of zero-cycles along finite maps

At each closed point upstairs, the coefficient is the coefficient at its image
times the length of the local fibre. This formula retains ramification
multiplicities.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.FlatCurvePullback
noncomputable section
universe u
attribute [local instance] Classical.propDecidable

variable {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p]

/-- Pullback of closed-point cycles with lengths of local residue fibres. -/
def pullCycles : ZeroCycles.Cycle X →+ ZeroCycles.Cycle Y := FreeAbelianGroup.lift fun x =>
  letI := Fintype.ofFinite (Incidence.closedAbove p x)
  ∑ w : Incidence.closedAbove p x, fibreLength p w.val.val • point w.val

private theorem coeff_gen {S : Scheme.{u}} (x y : ClosedPoint S) :
    FreeAbelianGroup.coeff x (point y) = if y = x then 1 else 0 := by
  classical
  change FreeAbelianGroup.toFinsupp (.of y) x = _
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply]

theorem coeff_pullCycles (z : ZeroCycles.Cycle X) (w : ClosedPoint Y) :
    FreeAbelianGroup.coeff w (pullCycles p z) = FreeAbelianGroup.coeff (imagePoint p w) z * fibreLength p w.val := by
  classical
  suffices hh : (FreeAbelianGroup.coeff w).comp (pullCycles p) =
      (fibreLength p w.val) • FreeAbelianGroup.coeff (imagePoint p w) by
    simpa [nsmul_eq_mul, mul_comm] using DFunLike.congr_fun hh z
  apply FreeAbelianGroup.lift_ext
  intro x
  letI := Fintype.ofFinite (Incidence.closedAbove p x)
  change FreeAbelianGroup.coeff w (FreeAbelianGroup.lift _ (FreeAbelianGroup.of x)) =
    fibreLength p w.val • FreeAbelianGroup.coeff _ (point x)
  rw [FreeAbelianGroup.lift_apply_of, map_sum, coeff_gen]
  simp_rw [map_nsmul, coeff_gen]
  by_cases h : x = imagePoint p w
  · let j : Incidence.closedAbove p x := ⟨w,h.symm⟩
    rw [if_pos h, Finset.sum_eq_single j, if_pos (show j.val = w from rfl)]
    · intro t _ ht
      rw [if_neg (fun eq => ht (Subtype.ext eq)), smul_zero]
    · simp
  · rw [if_neg h, smul_zero]
    exact Finset.sum_eq_zero (fun t _ => by
      rw [if_neg (fun eq => h ((congrArg (imagePoint p) eq).symm.trans t.property).symm), smul_zero])

end
end ConjectureEGeometry.FlatCurvePullback
