import ConjectureE.Gabber.AffineProbes

/-! # Root-of-unity scalars on an affine test -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

namespace Probe

variable {U V : Probe X}

def scalar (U : Probe X) (x : Sec (μ X n) U.test) : U.Rˣ :=
  Units.map (Scheme.ΓSpecIso (.of U.R)).hom.hom.toMonoidHom (rootUnit n x)

theorem scalar_add (x y : Sec (μ X n) U.test) : U.scalar (x+y) = U.scalar x * U.scalar y := by
  rw [scalar,Cyclic.root_add,map_mul]
  rfl

theorem scalar_zero (U : Probe X) : U.scalar (0 : Sec (μ X n) U.test) = 1 := by
  rw [scalar,Cyclic.root_zero,map_one]

theorem scalar_pow (x : Sec (μ X n) U.test) : U.scalar x ^ n = 1 := by
  rw [scalar,← map_pow,rootUnit_pow,map_one]

theorem scalar_inv (x : Sec (μ X n) U.test) :
    Units.map (Scheme.ΓSpecIso (.of U.R)).inv.hom.toMonoidHom (U.scalar x) = rootUnit n x :=
  (Units.mapEquiv
    (Scheme.ΓSpecIso (.of U.R)).commRingCatIsoToRingEquiv.toMulEquiv).symm_apply_apply _

theorem scalar_res (f : U.Map V) (x : Sec (μ X n) U.test) :
    V.scalar (res _ f.site x) = Units.map f.hom.toMonoidHom (U.scalar x) := by
  apply (Units.mapEquiv
    (Scheme.ΓSpecIso (.of V.R)).symm.commRingCatIsoToRingEquiv.toMulEquiv).injective
  change Units.map (Scheme.ΓSpecIso (.of V.R)).inv.hom.toMonoidHom _ =
    Units.map (Scheme.ΓSpecIso (.of V.R)).inv.hom.toMonoidHom _
  rw [scalar_inv,← gamma_unit,scalar_inv,rootUnit_res]
  rfl

end Probe

end Twist

end
end ConjectureE.Gabber
