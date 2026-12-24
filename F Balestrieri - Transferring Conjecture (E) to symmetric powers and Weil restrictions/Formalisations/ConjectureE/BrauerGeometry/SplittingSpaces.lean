import ConjectureE.BrauerGeometry.TensorAction
import ConjectureE.BrauerGeometry.FibreComparisonFixed
import ConjectureE.BrauerGeometry.GaloisFrame
import ConjectureE.BrauerGeometry.FibreFinite
import ConjectureE.BrauerGeometry.TensorVanish
import ConjectureE.Core.SplittingSpaces

/-! # Splitting spaces for torsion Brauer classes on projective varieties -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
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
variable {m : ℕ}

open OpenPair
namespace Veronese

variable {E : Twisted z ⊤ 1} {a b : Point z ⊤}

open Param BrauerGeometry.Image AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K k : Type} [Field K] [Field k]
variable {D : Coordinates E}

open Weight.Fibre

/-- A fibre is projective space over the field of the given point
whenever the original Brauer class splits there. -/
theorem split_fibre [CharZero k] (p : X ⟶ space k) {j : Y ⟶ overP p D.d}
    [IsClosedImmersion j] [Smooth (j ≫ first p D.d)]
    (hn : 0 < n) (h : E.Bundle (m+1)) (hr : ∀ C : Frame D m, (C.chart p hn).Realizes j)
    (F : Type) [Field F] (y : space F ⟶ X)
    (hy : brauerPullback y (kummerBrauer X n hn (classOf.{0} z)) = 0) :
    Nonempty (Over.mk (projectiveStructure F m) ≅
      Over.mk (pullback.fst y (j ≫ first p D.d))) := by
  haveI : CharZero F := charZero_of_injective_ringHom (Spec.preimage (y ≫ p)).hom.injective
  obtain ⟨A⟩ := (Weight.vanish_iff y z hn).mp hy
  obtain ⟨L,_,_,_,_,P,C,g,hg⟩ := finite_framed_lift A D h
  let Ω := AlgebraicClosure L
  let Q := P.extend (IsScalarTower.toAlgHom F L Ω)
  exact C.split hn (hr C) (P.scalar.comp g.hom) hg (coordinateAction E Q g C.e)
    (coordinateAction_semilinear E Q g C.e) (coordinateAction_fixed E P g C.e)
    (tensor_action C Q g)

/-- Projectivization of a twisted vector bundle of positive rank,
with the tautological vanishing and split-fibre properties. -/
theorem space_of_coordinates [CharZero k] (p : X ⟶ space k) (hp : Variety p)
    (hn : 0 < n) (h : E.Bundle (m+1)) (D : Coordinates E) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Smooth f ∧ ProjectiveOver (f ≫ p) ∧
      brauerPullback f (kummerBrauer X n hn (classOf.{0} z)) = 0 ∧
      ∀ (F : Type) [Field F] (y : space F ⟶ X),
        brauerPullback y (kummerBrauer X n hn (classOf.{0} z)) = 0 →
          Nonempty (Over.mk (projectiveStructure F m) ≅ Over.mk (pullback.fst y f)) := by
  obtain ⟨Y,j,hj,hs,hp',hr⟩ := Frame.descend (D := D) p hn hp h
  exact ⟨Y,j ≫ first p D.d,hs,hp',kills h hr,split_fibre p hn h hr⟩

/-- Projective splitting spaces over arbitrary fields of characteristic zero. -/
theorem splitting_spaces (k : Type) [Field k] [CharZero k] : SplittingSpaces k := by
  intro X p hp b
  haveI := hp.integral p
  haveI := hp.smooth
  obtain ⟨n,hn,hb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion b)
  obtain ⟨x,hx⟩ := kummer_lift_of_charZero X n p hn b hb
  obtain ⟨z,rfl⟩ := represented x
  have he : kummerBrauer X n hn (classOf.{0} z) = b := Subtype.ext hx
  obtain ⟨E,m,hm,h⟩ := projective_bundle p hp.projective z hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨D⟩ := coordinates E p hp.projective h hm
  obtain ⟨Y,f,hs,hp',hc,hf⟩ := space_of_coordinates p hp hn h D
  rw [← he]
  exact ⟨Y,f,hs,hp',hc,fun F _ y a => ⟨m,hf F y a⟩⟩

end Veronese
end Twist
end
end ConjectureE.Gabber
