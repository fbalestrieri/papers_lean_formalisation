import ConjectureE.ProjectiveSpace.CartesianGluing
import ConjectureE.Regular.RegularTests
import ConjectureEGeometry.AffineCover

/-! # Equations on arbitrary base changes of the monic cover -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open ConjectureEGeometry.AffineCover
namespace ConjectureE.Monic
open ProjectiveSpace ProjectiveSpace.Equations
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {k I S : Type} [Field k] [SemilatticeInf S]
    {p : X ⟶ Spec (.of k)} {D : ChartRings S} {L : Equations D I} {m d : ℕ}

variable {T : Scheme.{0}} {A : Atlas p D} {b : T ⟶ X}
    {R B : Type} [CommRing R] [CommRing B]
    {x : Spec (.of R) ⟶ T} {y : Spec (.of B) ⟶ T}

/-- An affine point of T in one of the chosen frames on X. -/
structure Test (A : Atlas p D) (L : Equations D I) (b : T ⟶ X)
    {R : Type} [CommRing R] (x : Spec (.of R) ⟶ T) where
  V : L.Triv
  r : V.R →+* R
  comm : Spec.map (CommRingCat.ofHom r) ≫ A.inc V.U = x ≫ b

namespace Test
open System

variable (u : Test A L b x) (v : Test A L b y)

def ratio (i : I) := u.r (D.res u.V.le (L.s u.V.idx i))

theorem ratio_self : u.ratio u.V.idx = 1 := by rw [ratio,L.diag,map_one,map_one]

end Test
end
end ConjectureE.Monic
