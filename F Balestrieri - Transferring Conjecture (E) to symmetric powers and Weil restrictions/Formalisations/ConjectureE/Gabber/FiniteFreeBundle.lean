import ConjectureE.Gabber.BundleIdeal

/-! # A twisted bundle on the entire finite free covering scheme -/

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

open OpenPair
namespace Principal
variable {z : Representative (space R) n} {W : (space R).Opens}

variable {k : Type} [Field k] [Infinite k] (p : space R ⟶ space k) [LocallyOfFiniteType p]

include p in
theorem finite_free_bundle [Nontrivial R] (z : Representative (space R) n) (hn : 0 < n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Nontrivial B ∧
      Module.Finite R B ∧ Module.Free R B ∧
      HasBundle (pullRep (spec (algebraMap R B)) z) ⊤ := by
  obtain ⟨B,hB,hA,hN,hF,hL,hU⟩ := local_lines z
  haveI : IsFinite (spec (algebraMap R B)) :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr
      (RingHom.finite_algebraMap.mpr hF)
  refine ⟨B,hB,hA,hN,hF,hL,global_bundle (spec (algebraMap R B) ≫ p) hn ?_⟩
  intro t
  obtain ⟨U,ht,F,h⟩ := hU t
  exact ⟨U,ht,F,1,one_pos,h⟩

end Principal

end Twist

end
end ConjectureE.Gabber
