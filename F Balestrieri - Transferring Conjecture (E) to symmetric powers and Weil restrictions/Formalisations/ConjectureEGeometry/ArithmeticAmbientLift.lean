import ConjectureEGeometry.GeometricAction

/-! # Geometric degree-two cohomology and its Galois invariants

The geometric group is H² with coefficients in μₙ after base change to an
algebraic closure. We define its subgroup fixed by the Galois action and the
geometric pullback along a morphism.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
open ZeroCycles KummerSequence
universe u
noncomputable section
variable {k : Type u} [Field k] {X T : Scheme.{u}}

abbrev GeometricH2 (p : X ⟶ Spec (.of k)) (n : ℕ) :=
  Sheaf.H.{u} (rootsOfUnity (scalarExtension (AlgebraicClosure k) p) n) 2

def invariantH2 (p : X ⟶ Spec (.of k)) (n : ℕ) : AddSubgroup (GeometricH2 p n) where
  carrier := {a | ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, rootsGaloisAction p n 2 σ a = a}
  zero_mem' := fun σ => map_zero _
  add_mem' {a b} ha hb σ := by rw [map_add, ha, hb]
  neg_mem' {a} ha σ := by rw [map_neg, ha]

abbrev geometricPullback (p : T ⟶ Spec (.of k)) (i : X ⟶ T) (n : ℕ) :=
  rootsPullback (LocalBaseChange.map (AlgebraicClosure k) i p) n 2

end
end ConjectureEGeometry.EtaleBrauer
