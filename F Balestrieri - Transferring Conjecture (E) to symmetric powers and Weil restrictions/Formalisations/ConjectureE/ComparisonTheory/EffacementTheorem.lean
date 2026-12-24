import ConjectureE.ComparisonTheory.LocalVanishing
import ConjectureE.ComparisonTheory.GenericComparison
import ConjectureE.ComparisonTheory.DimensionDrop
import Mathlib.RingTheory.WittVector.IsPoly

/-! # Generic effacement by induction on the dimension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open Curves Infinitesimal SheafLift
variable {B D E F Z W L : Scheme.{0}} {k : ℕ}
open SmoothDimension

theorem killed_dimension (hn : 0 < n) (hk : 0 < k) (hk' : k ≤ 2) (m : ℕ)
    (p : X ⟶ Spec CField) [SmoothOfRelativeDimension m p]
    [IsAffine X] [IsIntegral X] (u : Singular (points p) (ZMod n) k) : Killed u := by
  induction m generalizing X with
  | zero => exact killed_point hk u
  | succ m ih =>
    obtain ⟨A⟩ := drop_dimension (m := m) p
    haveI := isIntegral_of_isOpenImmersion A.i
    haveI := SmoothOfRelativeDimension.smooth m A.q
    apply killed_of_restrict A.i A.eq
    obtain ⟨E,hE,hE',h,hh,Z,g,hg,q,s,hs,w,t,ht⟩ :=
      curve_descent A.chart hn hk hk' (restrict (analyticMap A.i A.eq) (ZMod n) k u)
    apply killed_of_restrict g (LineBundle.assoc_over A.q w)
    rw [ht]
    haveI : SmoothOfRelativeDimension m (h ≫ A.q) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 m h A.q
    exact (ih (h ≫ A.q) t).section q rfl s hs

/-- On a smooth affine integral complex variety, a positive-degree
class in degree at most two dies on a nonempty affine étale chart. -/
theorem generic_effacement (hn : 0 < n) : GenericEffacement n 2 := by
  intro X p hp hX hi k hk hk' u
  obtain ⟨m,hm⟩ := global_dimension p
  exact killed_dimension hn hk hk' m p u

/-- Local vanishing at every point by the finite projection and transfer. -/
theorem effacement (p : X ⟶ Spec CField) [Smooth p] (hn : 0 < n) :
    Effaceable p n 2 := GenericEffacement.local_vanish (generic_effacement hn) p

end
end ConjectureE.ComparisonTheory
