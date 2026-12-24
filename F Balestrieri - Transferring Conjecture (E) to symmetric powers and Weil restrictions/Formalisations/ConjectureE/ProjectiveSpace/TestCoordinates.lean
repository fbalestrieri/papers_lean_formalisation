import ConjectureE.Monic.ParameterAtlas
import ConjectureE.ProjectiveSpace.FiniteProjective

/-! # Evaluation of the coordinates of the projective atlas -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
open Monic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k R : Type} [Field k] [CommRing R] {X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ Spec (.of k)) (j : X ⟶ Proj (projGrading k n)) [IsAffineHom j]

local notation "G" => projGrading k n
local notation "Xi" i:arg => MvPolynomial.X (R := k) i

theorem standard_chart_fromSpec (i : Fin (n+1)) :
    Spec.map (Proj.awayToSection G (Xi i)) ≫ chartMap k i =
      (Proj.isAffineOpen_basicOpen G _ (MvPolynomial.isHomogeneous_X k i)
        Nat.zero_lt_one).fromSpec := by
  let U := Proj.basicOpen G (Xi i)
  let hU := Proj.isAffineOpen_basicOpen G _ (MvPolynomial.isHomogeneous_X k i)
    Nat.zero_lt_one
  rw [← cancel_epi hU.isoSpec.hom,IsAffineOpen.isoSpec_hom,IsAffineOpen.toSpecΓ_fromSpec,
    ← Category.assoc]
  exact (Proj.basicOpenIsoSpec G _ (MvPolynomial.isHomogeneous_X k i)
    Nat.zero_lt_one).hom_inv_id_assoc _

variable {p j}
variable {x : Spec (.of R) ⟶ X}
    (u : Test (affineAtlas p j) (standardEquations j) (𝟙 X) x)

def testMap : chartRing k u.V.idx →+* R :=
  u.r.comp (Proj.awayToSection G (Xi u.V.idx) ≫
    j.appLE (Proj.basicOpen G (Xi u.V.idx)) u.V.U.val u.V.le).hom

theorem testMap_over :
    Spec.map (CommRingCat.ofHom (testMap u)) ≫ chartMap k u.V.idx = x ≫ j := by
  rw [testMap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  change Spec.map (CommRingCat.ofHom u.r) ≫ Spec.map (Proj.awayToSection G (Xi u.V.idx) ≫
    j.appLE (Proj.basicOpen G (Xi u.V.idx)) u.V.U.val u.V.le) ≫ _ = _
  rw [Spec.map_comp,Category.assoc,standard_chart_fromSpec,
    IsAffineOpen.SpecMap_appLE_fromSpec j _ (affine_chart j u.V.U),← Category.assoc]
  exact congrArg (· ≫ j) (u.comm.trans (Category.comp_id _))

theorem test_coordinates :
    ∃ c : k →+* R, x ≫ j = affinePoint c u.ratio u.V.idx u.ratio_self := by
  refine ⟨(testMap u).comp (chartConstants k u.V.idx),?_⟩
  rw [← testMap_over u,← show affinePoint (chartConstants k u.V.idx)
    (coordinate k u.V.idx) u.V.idx (coordinate_self _) = chartMap k u.V.idx from
      universal_coordinate _,affinePoint_natural]
  rfl

end
end ConjectureE.ProjectiveSpace
