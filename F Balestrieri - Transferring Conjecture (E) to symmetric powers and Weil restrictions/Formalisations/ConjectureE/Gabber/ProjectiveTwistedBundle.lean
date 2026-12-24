import ConjectureE.Gabber.HyperplaneSections

/-! # Existence of a twisted vector bundle on a smooth projective variety -/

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

variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k)

theorem affine_cuts (hp : ProjectiveOver p) (z : Representative X n) : AffineCuts z := by
  intro T ht
  haveI := ht.to_subtype
  obtain ⟨d,j,hj,_⟩ := hp
  obtain ⟨u,hU,hT⟩ := SymmetricPowerCharts.exists_common_affine j (𝟙 X) (fun t : T => t.val)
  exact ⟨_,ProjLine.scale j z u,hU,fun t h => hT ⟨t,h⟩,ProjLine.cuts j z u⟩

/-- A positive rank bundle of weight one for every representative of a
degree-two class with coefficients in the roots of unity. -/
theorem projective_bundle [IrreducibleSpace X] [Smooth p] (hp : ProjectiveOver p)
    (z : Representative X n) (hn : 0 < n) : HasBundle z ⊤ :=
  bundle_of_cuts p hp z hn (affine_cuts p hp z)

end Twist

end
end ConjectureE.Gabber
