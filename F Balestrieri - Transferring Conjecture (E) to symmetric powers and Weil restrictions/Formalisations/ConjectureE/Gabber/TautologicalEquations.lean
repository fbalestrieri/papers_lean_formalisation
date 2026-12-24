import ConjectureE.Gabber.ChartFrames

/-! # Equations of the tautological line in the constant bundle -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace ProjLine
open ProjectiveSpace AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ} (j : X ⟶ Proj (projGrading k d))
local notation "gr" => projGrading k d
local notation "Idx" => Fin (d+1)

variable (z : Representative X n)

def localEq (i : Idx) :
    (standard z (patch j i) (d+1)).Hom (standard z (patch j i) (d+1)) where
  app a :=
    { toFun := fun (x : Idx → a.R) l => x l - x i * frame j a.inside l
      map_add' := fun (x y : Idx → a.R) => by
        funext l
        change (x l + y l) - (x i + y i) * frame j a.inside l =
          (x l - x i * frame j a.inside l) + (y l - y i * frame j a.inside l)
        rw [add_mul]; abel
      map_smul' := fun t (x : Idx → a.R) => by
        funext l
        change t * x l - t * x i * frame j a.inside l = t * (x l - x i * frame j a.inside l)
        rw [mul_sub,mul_assoc] }
  natural {a b} f x := by
    change Idx → a.R at x
    funext l
    change f.hom (x l - x i * frame j a.inside l) =
      f.hom (x l) - f.hom (x i) * frame j b.inside l
    rw [map_sub,map_mul,frame_nat]

variable [IsClosedImmersion j]

def pull (i : Idx) : PullOpen (patch j i) := by
  haveI := ProjectiveSpace.proper k d
  exact PullOpen.affine (j ≫ projectiveStructure k d)
    ((Proj.isAffineOpen_basicOpen gr (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one).preimage j)

def eqTarget (i : Idx) := (pull j i).push (standard z (patch j i) (d+1)) ⊤

def equations : (standard z ⊤ (d+1)).Hom (Twisted.product (eqTarget j z)) :=
  toProduct (eqTarget j z) fun i =>
    ((pull j i).pushHom ⊤ (localEq j z i)).comp
      ((pull j i).unit (standard z ⊤ (d+1)) le_top)

abbrev line := (equations j z).kernel

end ProjLine

end Twist

end
end ConjectureE.Gabber
