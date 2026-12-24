import ConjectureE.GeometricCohomology.AlongBoundary

/-! # Lifting a section through the cokernel projection -/

open AlgebraicGeometry ConjectureEGeometry
namespace ConjectureE.SheafLift.Boundary
open LowDegree RootTrace Infinitesimal
noncomputable section

variable {X : Scheme.{0}}
local notation "μ" => KummerSequence.rootsOfUnity

def Solved (n : ℕ) (W : X.Etale) (z : Sec (nextObj (μ X n)) W) : Prop :=
  ∃ x : Sec (mid (μ X n)) W, atTest (proj (μ X n)) W x = z

end
end ConjectureE.SheafLift.Boundary
