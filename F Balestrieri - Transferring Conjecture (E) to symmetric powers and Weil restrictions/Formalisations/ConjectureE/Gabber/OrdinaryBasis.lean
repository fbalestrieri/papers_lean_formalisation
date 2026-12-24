import ConjectureE.Gabber.AffineWindow
import ConjectureE.Gabber.OrdinaryComparison
import ConjectureE.Gabber.CartesianEquivalences

/-! # A basis on an affine chart gives a compatible trivialisation -/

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

namespace Ordinary
variable {F H J} {U : Probe X}

variable (D : Window W)

def iso (E : F.Ordinary D.P) (K : H.Ordinary D.P) (e : E.obj ≃ₗ[D.R] K.obj) : F.Iso H where
  app a := (E.cart a (D.toPoint a)).transport (K.cart a (D.toPoint a)) e
  natural {a b} f x := by
    refine congrFun ((E.cart a (D.toPoint a)).determine
      ((H.cart f).lin.pre ((E.cart a (D.toPoint a)).transport (K.cart a (D.toPoint a)) e))
      ((F.cart f).lin.post ((E.cart b (D.toPoint b)).transport (K.cart b (D.toPoint b)) e)) ?_) x
    intro m
    simp only [Function.comp_apply,Cartesian.transport_apply,E.natural,K.natural,D.point_comp]

theorem basis (E : F.Ordinary D.P) (e : E.obj ≃ₗ[D.R] (Fin m → D.R)) :
    F.HasBasis m := ⟨iso D E ((scal z W D.P).copies m) e⟩

theorem basis_of_free (E : F.Ordinary D.P) (h : F.Bundle m)
    [Module.Free D.R E.obj] : F.HasBasis m := by
  obtain ⟨hF,_,hr⟩ := E.bundle D.inside h
  by_cases hn : Nontrivial D.R
  · haveI := hn
    obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum D.R))
    have he := hr q
    rw [Module.rankAtStalk_eq_finrank_of_free] at he
    exact basis D E (Module.finBasisOfFinrankEq D.R E.obj he).equivFun
  · haveI : Subsingleton D.R := not_nontrivial_iff_subsingleton.mp hn
    haveI : Subsingleton E.obj := Module.subsingleton D.R _
    exact basis D E (LinearEquiv.ofSubsingleton _ _)

end Ordinary

end Twisted

end Twist

end
end ConjectureE.Gabber
