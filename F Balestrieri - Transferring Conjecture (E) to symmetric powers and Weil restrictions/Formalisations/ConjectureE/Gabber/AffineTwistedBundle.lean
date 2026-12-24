import ConjectureE.Gabber.TwistedDirectImage
import ConjectureE.Gabber.ChangeWindow

/-! # Twisted bundles on every affine open over an infinite field -/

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
variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k) [LocallyOfFiniteType p]

theorem empty_bundle (z : Representative X n) (h : ¬ (W : Set X).Nonempty) :
    HasBundle z W := by
  let F : Twisted z W 1 :=
    { obj := fun a => mods a.R a.R
      map := fun f => f.hom
      cart := fun f => Cartesian.ring _
      id := fun _ _ => rfl
      comp := fun _ _ _ => rfl
      weight := by
        intro a b f u x
        haveI : Subsingleton b.R := by
          by_contra! hR
          obtain ⟨t⟩ := (inferInstance : Nonempty (PrimeSpectrum b.R))
          exact h ⟨_,b.inside t⟩
        exact Subsingleton.elim (α := b.R) _ _ }
  have hv := Twisted.scalar_bundle z W
  exact ⟨F,1,one_pos,hv.finite,hv.proj,hv.rank⟩

include p in
theorem affine_open_bundle (z : Representative X n) (hn : 0 < n) (h : IsAffineOpen W) :
    HasBundle z W := by
  by_cases he : (W : Set X).Nonempty
  · let U := Window.ofAffine h
    haveI := U.nontrivial he
    exact U.has_bundle (Principal.affine_bundle (U.P.map ≫ p) (pullRep U.P.map z) hn)
  · exact empty_bundle z he

end Twist

end
end ConjectureE.Gabber
