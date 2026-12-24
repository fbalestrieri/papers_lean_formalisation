import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Interpolation over a square-zero ideal

Three lifts with common reduction may be combined by subtracting
the first lift from the sum of the other two. This linear calculation
will identify the group law on infinitesimal points of a group scheme.
-/

namespace ConjectureE.Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

variable {T D R : Type} [CommRing T] [CommRing D] [CommRing R] (I : Ideal T)

variable {I}

variable (I)

variable {I}

open AlgebraicGeometry CategoryTheory

abbrev spec (f : R →+* T) := Spec.map (CommRingCat.ofHom f)

@[reassoc] theorem spec_comp (f : R →+* D) (g : D →+* T) :
    spec g ≫ spec f = spec (g.comp f) := by
  rw [spec,spec,spec,CommRingCat.ofHom_comp,Spec.map_comp]

end
end ConjectureE.Infinitesimal
