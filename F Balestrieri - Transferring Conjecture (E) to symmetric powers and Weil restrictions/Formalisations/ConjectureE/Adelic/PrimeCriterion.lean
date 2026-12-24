import ConjectureE.Adelic.ArithmeticReciprocity
import ConjectureE.Adelic.LiftingAssertion
import ConjectureE.Adelic.TwoReducedFamilies

/-! # A prime-by-prime criterion for exactness of the completed Brauer–Manin complex -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open Brauer ZeroCycle Infinitesimal SheafLift Lifting Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 85000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ space k) [IsProper p]

theorem lifting_iff_exact :
    LiftingAssertion p ↔ Function.Exact (diagonal p) (completedBrauerManin p) := by
  refine Iff.trans ?_ (lifts_iff_exact p local_line (canonical k)
    (finite_evaluation p) (field_sequence p))
  exact ⟨fun h u hu => h u (AddMonoidHom.ext hu),
    fun h u hu => h u (fun b => DFunLike.congr_fun hu b)⟩

/-- Exactness for the completed groups is equivalent to division of
the error inside the orthogonal subgroup, prime by prime. -/
theorem prime_reduction [Nonempty X] [Finite (ModuloConstants p)] :
    (completedBrauerManin p).ker = (diagonal p).range ↔
      ∀ l : ℕ, Nat.Prime l → ∀ z ∈ ordinaryKernel p,
        ∃ a : CH0 p, ∃ w ∈ ordinaryKernel p, z - allLoc p a = l • w := by
  rw [← AddMonoidHom.exact_iff]
  exact (lifts_iff_exact p local_line (canonical k) (finite_evaluation p) (field_sequence p)).symm.trans
    (lifts_iff_prime p local_line (canonical k) (finite_evaluation p) (field_sequence p))

end
end ConjectureE.Adelic
