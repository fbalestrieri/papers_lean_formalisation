import Transfer.ReconstructionIntegral

/-! # Birational models of the full symmetric quotient

Starting with a common open in the entire quotient, intersect it with
the configuration open. For the singleton power the ordered product
has one factor and the permutation group acts trivially.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer
open ZeroCycle GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

variable [NumberField k] {m : ℕ}

local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))

variable {d : ℕ} (j : X ⟶ Proj (projGrading k d)) [IsClosedImmersion j]

theorem symmetricModel_of_quotient (hp : Variety p)
    (hm : 1 ≤ m) (hj : j ≫ projectiveStructure k d = p)
    (h : CommonOpen (quotientStructure p (i := j) G) q) : SymmetricModel p m q := by
  by_cases he : m = 1
  · subst m
    haveI := BrauerGeometry.Quotient.integral p j 1 hp
    haveI := GeometricallyIntegral.isIntegral_of_subsingleton
      (quotientStructure p (i := j) (Set.univ : Set (Equiv.Perm (Fin 1))))
    haveI := singleton_nonempty (i := j) hp
    exact .inl ⟨rfl,common_singleton (i := j) hp
      (h.restrict_left (globalConfiguration p (i := j) (Fin 1)).ι)⟩
  exact .inr ⟨by omega,d,j,inferInstance,hj,h⟩

/-- Theorem 1.2 starting directly from a smooth projective integral
variety birational to the full quotient of the m-fold product by all
permutations. -/
theorem theorem_1_2_of_quotient (hp : Variety p)
    (hE : letI := hp.proper p; ExactAfter p) (fin : FiniteOverExtensions p)
    (hm : 1 ≤ m) (hj : j ≫ projectiveStructure k d = p)
    [IsIntegral Y] [Smooth q] (hq : ProjectiveOver q)
    (h : CommonOpen (quotientStructure p (i := j) G) q) :
    letI := hq.proper q
    ExactAfter q :=
  theorem_1_2_of_integral hp hE fin hq (symmetricModel_of_quotient j hp hm hj h)

end
end ConjectureE.Transfer
