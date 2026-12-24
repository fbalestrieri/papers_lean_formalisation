import ConjectureEGeometry.WeilProper
import ConjectureEGeometry.WeilRationalPoints

/-! # Evaluation of a family of local points under a Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ZeroCycles WeilEvaluation ProjectiveWeil
open scoped TensorProduct
namespace ConjectureE.Weil
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k K F : Type} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] {R X : Scheme.{0}}
    (p : R ⟶ Spec (.of k)) (q : X ⟶ Spec (.of K))
    (ε : scalarExtension K p ⟶ X) (hε : ε ≫ q = extensionStructure K p)

abbrev Section (F : Type) [Field F] [Algebra k F] :=
  {s : Spec (.of F) ⟶ scalarExtension F p // s ≫ extensionStructure F p = 𝟙 _}

attribute [local instance] MvPolynomial.gradedAlgebra

variable {B : Type} [Field B] [Algebra k B] [Algebra F B] [IsScalarTower k F B]
    [Algebra K B] [IsScalarTower k K B]

def atPoint (B : Type) [Field B] [Algebra k B] [Algebra F B] [IsScalarTower k F B]
    [Algebra K B] [IsScalarTower k K B] (s : Section p F) : Section q B :=
  ⟨scalarPoint B _ s.val s.property ≫ localEvaluationMap K p q ε hε F B,
    by rw [Category.assoc, localEvaluationMap_over, scalarPoint_structure]⟩

end
end ConjectureE.Weil
