import Transfer.BirationalLines
import Hironaka.Algebra.Proj.BaseChange

/-! # Joining two points in projective space via the all-ones point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open ProjectiveSpace AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projective_lines (k : Type) [Field k] (n : ℕ) :
    FibreLines (projectiveStructure k n) := by
  intro L _ x y he
  let c := (Spec.preimage (x ≫ projectiveStructure k n)).hom
  let z := spec c ≫ ones k n
  have H (a : space L ⟶ Proj (projGrading k n))
      (ha : a ≫ projectiveStructure k n = spec c) :
      Linked (projectiveStructure k n) a z := by
    obtain ⟨v,i,hi,rfl⟩ := exists_coordinates c a ha
    let w : Fin (n+1) → L[X] := fun j =>
      Polynomial.C (v j) + Polynomial.X * (1 - Polynomial.C (v j))
    have hw : w i = 1 := by simp [w,hi]
    let h := affinePoint (Polynomial.C.comp c) w i hw
    have e (b : L) : (Polynomial.evalRingHom b).comp (Polynomial.C.comp c) = c :=
      RingHom.ext fun _ => Polynomial.eval_C
    have e₀ : (Polynomial.evalRingHom (0 : L)) ∘ w = v := by
      funext j
      simp [w]
    have e₁ : (Polynomial.evalRingHom (1 : L)) ∘ w = fun _ => 1 := by
      funext j
      simp [w]
    refine ⟨h,?_,?_,?_⟩
    · simp only [h,atMap,affinePoint_natural,e,e₀]
    · simp only [h,atMap,affinePoint_natural,e,e₁,z,← ones_at i,spec,
        RingHom.comp_id,Function.comp_def,map_one]
    unfold h
    rw [ha,affinePoint_over,lineBase,toBase,spec,← Spec.map_comp]
    rfl
  have hx : x ≫ projectiveStructure k n = spec c := (Spec.map_preimage _).symm
  exact ⟨z,H x hx,H y (he.symm.trans hx)⟩

theorem proj_lines (k : Type) [Field k] (n : ℕ) :
    FibreLines (Proj.projToSpec (Fin n) k) := by
  cases n with
  | zero =>
    intro L _ x _ _
    let a := x (IsLocalRing.closedPoint L)
    exact (a.not_irrelevant_le ((Proj.irrelevant_le_span_range_X _ _).trans
      (Ideal.span_le.mpr (by rintro _ ⟨i,_⟩; exact Fin.elim0 i)))).elim
  | succ n => exact projective_lines k n

end
end ConjectureE.Transfer.Birational
