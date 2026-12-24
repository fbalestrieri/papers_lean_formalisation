import ConjectureE.Gabber.TwistIsomorphisms
import ConjectureE.Gabber.CartesianAssoc

/-! # Rearranging twisted tensor products and their powers -/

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

namespace Twisted
variable (F : Twisted z W r)

open scoped TensorProduct
variable {s t m l : ℕ} (H : Twisted z W s) (J : Twisted z W t)

def assoc : ((F.tensor H).tensor J).Iso (F.tensor (H.tensor J)) :=
  tensor_source (fun a => TensorProduct.assoc a.R _ _ _) (by
    intro a b f x y
    exact (F.cart f).assoc (H.cart f) (J.cart f) x y)

def swap : (F.tensor (H.tensor J)).Iso (H.tensor (F.tensor J)) :=
  (F.assoc H J).symm.trans (((F.comm H).tensor (Iso.refl J)).trans (H.assoc F J))

def exchange {u : ℕ} (K : Twisted z W u) :
    ((F.tensor H).tensor (J.tensor K)).Iso ((F.tensor J).tensor (H.tensor K)) :=
  (F.assoc H (J.tensor K)).trans (((Iso.refl F).tensor (H.swap J K)).trans
    (F.assoc J (H.tensor K)).symm)

def tensor_power : ∀ i : ℕ, ((F.tensor H).power i).Iso ((F.power i).tensor (H.power i))
  | 0 => (unitLeft (scalars _ _)).symm
  | i+1 => ((tensor_power i).tensor (Iso.refl (F.tensor H))).trans
      ((F.power i).exchange (H.power i) F H)

end Twisted

end Twist

end
end ConjectureE.Gabber
