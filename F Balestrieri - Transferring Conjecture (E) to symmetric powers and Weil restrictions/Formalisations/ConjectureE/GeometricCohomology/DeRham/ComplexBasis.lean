import ConjectureE.GeometricCohomology.DeRham.Pullback
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Real bases for complex coordinate spaces -/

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

local notation "V" n:arg => Fin n → ℂ

def pairedIndex (n : ℕ) : (Fin n × Fin 2) ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- The basis in complex orientation order, with the real and imaginary
directions of each coordinate consecutive. -/
def complexBasis (n : ℕ) : Basis (Fin (2*n)) ℝ (V n) :=
  (Pi.basis (fun _ : Fin n => Complex.basisOneI)).reindex
    ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans (pairedIndex n))

theorem complexBasis_pair (i : Fin n) (j : Fin 2) :
    complexBasis n (pairedIndex n (i,j)) = Pi.single i (![1,Complex.I] j) := by
  rw [complexBasis,Basis.reindex_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Pi.basis_apply,Complex.coe_basisOneI]
  rfl

theorem complexBasis_re (i : Fin n) :
    complexBasis n (pairedIndex n (i,0)) = Pi.single i 1 :=
  complexBasis_pair i 0

theorem complexBasis_im (i : Fin n) :
    complexBasis n (pairedIndex n (i,1)) = Pi.single i Complex.I :=
  complexBasis_pair i 1

theorem complexBasis_two : ⇑(complexBasis 2) =
    ![Pi.single 0 1,Pi.single 0 Complex.I,Pi.single 1 1,Pi.single 1 Complex.I] := by
  funext i
  fin_cases i
  · exact complexBasis_re 0
  · exact complexBasis_im 0
  · exact complexBasis_re 1
  · exact complexBasis_im 1

end DeRham

end
end ConjectureE.GeometricCohomology
