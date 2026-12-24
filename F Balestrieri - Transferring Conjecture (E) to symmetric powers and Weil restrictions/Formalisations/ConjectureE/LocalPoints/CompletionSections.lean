import ConjectureE.LocalApproximation.PrincipalApproximation

/-! # Local points over the completions of ℚ

A point at a place is a section of the structure morphism after base
change to the corresponding completion.
-/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.LocalPoints
open ZeroCycle Adelic
noncomputable section

variable {W : Scheme.{0}}

abbrev PointAt (q : W ⟶ Spec (.of ℚ)) (v : Place ℚ) :=
  {x : Spec (.of v.FieldAt) ⟶ localScheme q v // x ≫ Adelic.over q v = 𝟙 _}

end
end ConjectureE.LocalPoints
