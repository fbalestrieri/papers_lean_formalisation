import ConjectureE.GeometricCohomology.DeRham.FubiniStudy
import ConjectureE.GeometricCohomology.ProjectiveClosure

/-! # The induced Kähler form on a smooth projective threefold -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open CategoryTheory.Limits Module

open Lefschetz.Analytic DeRham
open scoped ContDiff
variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField} {m n : ℕ}

open ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "V" n:arg => Fin n → ℂ

namespace Polarization
open DeRham.Projective

variable {a : SmoothAtlas p m} (j : X ⟶ Proj (projGrading ℂ n))
    (hj : j ≫ projectiveStructure ℂ n = p) (ha : CompatibleAtlas a)

def induced : Form a ⊤ 2 := DeRham.pullback (smooth_map j hj (compatible n) ha) 2 (form n)

theorem induced_closed : d a ⊤ 2 (induced j hj ha) = 0 := by
  rw [induced,← pullback_d,closed,map_zero]

theorem induced_apply (x : Pt p) (u v : V m) :
    (induced j hj ha).val x ![u,v] = (form n).val (overMap j hj x)
      ![DeRham.tangent a (atlas n) (analyticMap j hj) x u,
        DeRham.tangent a (atlas n) (analyticMap j hj) x v] := by
  rw [induced,pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (form n).val (overMap j hj x) _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem induced_invariant (x : Pt p) (u v : V m) :
    (induced j hj ha).val x ![Complex.I • u,Complex.I • v] = (induced j hj ha).val x ![u,v] := by
  rw [induced_apply,induced_apply,tangent_complex j hj (compatible n) ha]
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul]
  exact invariant _ _ _

variable [IsClosedImmersion j]

theorem induced_positive [SmoothOfRelativeDimension m p]
    (x : Pt p) (u : V m) (hu : u ≠ 0) : 0 < (induced j hj ha).val x ![u,Complex.I • u] := by
  haveI := ProjectiveGraph.projective_dimension ℂ n
  have hi := tangent_injective j hj (compatible n) ha x
  have h : DeRham.tangent a (atlas n) (analyticMap j hj) x u ≠ 0 :=
    fun e => hu (hi (e.trans (map_zero _).symm))
  rw [induced_apply,tangent_complex j hj (compatible n) ha]
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul]
  rw [tangent_complex j hj (compatible n) ha] at h
  exact positive _ _ h

end Polarization
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
