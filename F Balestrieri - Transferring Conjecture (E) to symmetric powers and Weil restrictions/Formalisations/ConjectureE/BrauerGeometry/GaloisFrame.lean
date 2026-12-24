import ConjectureE.BrauerGeometry.TensorCharts
import ConjectureE.BrauerGeometry.GaloisAbsolute
import ConjectureE.BrauerGeometry.GaloisSplit
import ConjectureE.BrauerGeometry.GaloisTensors
import ConjectureE.BrauerGeometry.ImageGeometric

/-! # Split projective fibres from a semilinear action in a tensor frame -/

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
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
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
namespace Frame

open ProjectiveSpace
variable {F L Ω : Type} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
    [Algebra L Ω] [IsScalarTower F L Ω] [CharZero F] [FiniteDimensional F L]
    [IsGalois F L] [IsAlgClosure L Ω]
    (C : Frame D m) {p : X ⟶ space k} {j : Y ⟶ overP p D.d} {y : space F ⟶ X}

/-- The projective fibre is split if the semilinear action in one
geometric frame is genuine and is entrywise over the field of definition. -/
theorem split [IsClosedImmersion j] [Smooth (j ≫ first p D.d)]
    (hn : 0 < n) (hC : (C.chart p hn).Realizes j)
    (f : C.pt.R →+* L) (hf : spec f ≫ C.pt.P.map = spec (algebraMap F L) ≫ y)
    (T : Gal(Ω/F) → (Fin (m+1) → Ω) → (Fin (m+1) → Ω)) (h : Param.Veronese.Semilinear T)
    (hidL : ∀ (σ : Gal(Ω/F)), (∀ a : L, σ (algebraMap L Ω a) = algebraMap L Ω a) →
      ∀ x, T σ x = σ ∘ x)
    (he : ∀ σ, ∃ a : Ωˣ, ∀ x i,
      values D (C.l 0) (evalBasis C.e ((algebraMap L Ω).comp f) (T σ x)) i =
        a.val * σ (values D (C.l 0) (evalBasis C.e ((algebraMap L Ω).comp f) x) i)) :
    Nonempty (Over.mk (projectiveStructure F m) ≅
      Over.mk (pullback.fst y (j ≫ first p D.d))) := by
  have E (x) : Param.Veronese.values (Param.Veronese.mapped (forms D (C.l 0) C.e) f) (algebraMap L Ω) x =
      values D (C.l 0) (evalBasis C.e ((algebraMap L Ω).comp f) x) := by
    rw [Param.Veronese.values_mapped]
    exact funext (eval_forms_basis D (C.l 0) C.e _ x)
  have H := C.full.family C.e hn
  obtain ⟨B,hB,hb⟩ := (H.base f).descend_closure (C.full.specialize C.e f) T h hidL
    (by simpa only [E] using he)
  have ht : spec f ≫ spec (C.fieldMap p) = spec (algebraMap F L) ≫ y ≫ p := by
    rw [C.fieldMap_eq,← Category.assoc,hf,Category.assoc]
  haveI : IsFinite (spec (algebraMap F L)) := by
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  apply split_of_extension j y hB.absolute hB.absolute_over hC (spec (algebraMap F L))
    (spec f) hf
  intro K _ _ a z hz
  exact H.split_image (C.fieldMap p) f hB hb (y ≫ p) ht a z hz

end Frame
end Veronese
end Twist
end
end ConjectureE.Gabber
