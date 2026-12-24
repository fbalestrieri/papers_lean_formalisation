import ConjectureE.DivisionTheory.DescentComplex

/-! # Transporting bijectivity across a commutative square -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {i : Y ⟶ X}
    {E F : Level k} {n : ℕ}
open SheafLift.RootTrace SheafLift.Spread
open ConjectureEGeometry.ComplexPoints GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification
open GeometricCohomology.Lefschetz.Analytic ComparisonTheory
variable {q : Y ⟶ Spec CField} {s : Spec CField ⟶ space k}

theorem left_of_square {A B C D : Type} {f : A → B} {g : C → D} {u : A → C} {v : B → D}
    (hu : Function.Bijective u) (hv : Function.Bijective v) (hg : Function.Bijective g)
    (e : ∀ a, v (f a) = g (u a)) : Function.Bijective f := by
  constructor
  · intro x y he
    exact hu.1 (hg.1 (by rw [← e,← e,he]))
  · intro b
    obtain ⟨c,hc⟩ := hg.2 (v b)
    obtain ⟨a,rfl⟩ := hu.2 c
    exact ⟨a,hv.1 ((e a).trans hc)⟩

end
end ConjectureE.DivisionTheory
