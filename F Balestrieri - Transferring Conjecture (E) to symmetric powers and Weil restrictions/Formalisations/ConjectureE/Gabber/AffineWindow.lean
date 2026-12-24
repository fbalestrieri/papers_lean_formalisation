import ConjectureE.Gabber.OrdinaryTwists

/-! # The affine probe representing an open subset -/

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
variable {S T A B : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

/-- Explicit affine chart on an open subset of the base. -/
structure Window (W : X.Opens) where
  P : Probe X
  [imm : IsOpenImmersion P.map]
  range_eq : Set.range P.map = W

attribute [instance] Window.imm

namespace Window

abbrev R (U : Window W) := U.P.R

def ofAffine (h : IsAffineOpen W) : Window W where
  P := ⟨Γ(X,W),h.fromSpec⟩
  imm := inferInstanceAs (IsOpenImmersion h.fromSpec)
  range_eq := h.range_fromSpec

variable (U : Window W)

theorem inside : U.P.Inside W := by
  intro t
  change U.P.map t ∈ (W : Set X)
  rw [← U.range_eq]
  exact ⟨t,rfl⟩

def toProbe (D : Probe X) (h : D.Inside W) : U.P.Map D := by
  have he : Set.range D.map ⊆ Set.range U.P.map := by
    rw [U.range_eq]
    rintro _ ⟨t,rfl⟩
    exact h t
  let f := IsOpenImmersion.lift U.P.map D.map he
  let u := Spec.preimage f
  refine ⟨u.hom,?_⟩
  have hu : spec u.hom = f := Spec.map_preimage _
  rw [hu]
  exact IsOpenImmersion.lift_fac ..

abbrev toPoint (a : Point z W) := U.toProbe a.P a.inside

theorem unique {D : Probe X} (f g : U.P.Map D) : f = g := by
  apply Probe.Map.ext
  have e : CommRingCat.ofHom f.hom = CommRingCat.ofHom g.hom :=
    Spec.map_injective ((cancel_mono U.P.map).mp (f.comm.trans g.comm.symm))
  exact congrArg CommRingCat.Hom.hom e

theorem point_comp (f : Arrow a b) :
    (U.toPoint a).thenMap f.base = U.toPoint b := U.unique _ _

theorem nontrivial (h : (W : Set X).Nonempty) : Nontrivial U.R := by
  rw [← U.range_eq] at h
  obtain ⟨_,x,_⟩ := h
  exact (show PrimeSpectrum U.R from x).nontrivial

end Window

end Twist

end
end ConjectureE.Gabber
