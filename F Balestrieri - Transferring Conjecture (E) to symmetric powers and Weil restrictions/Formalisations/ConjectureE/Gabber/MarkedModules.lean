import ConjectureE.Gabber.AffineDescent
import Mathlib.RingTheory.Etale.Basic

/-! # Cartesian module data with locally chosen markings -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Algebra.TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Small modules on a variable affine scheme. -/
structure ModObj (R : Type) [CommRing R] where
  obj : Type
  [add : AddCommGroup obj]
  [mod : Module R obj]

attribute [instance] ModObj.add ModObj.mod
instance : CoeSort (ModObj R) Type := ⟨ModObj.obj⟩

abbrev mods (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : ModObj R := ⟨M⟩

namespace Cech

/-- A marking on an affine test may always be carried to an étale refinement.
Different markings of the same ring need not coincide. -/
structure Atlas (R : Type) [CommRing R] where
  Mark : ∀ (A : Type) [CommRing A] [Algebra R A], Type 1
  refine : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Algebra.Etale A B], Mark A → Nonempty (Mark B)

/-- A family with transition maps along *all* maps between marked tests. -/
structure Family {R : Type} [CommRing R] (D : Atlas R) where
  obj : ∀ {A : Type} [CommRing A] [Algebra R A], D.Mark A → ModObj A
  map : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (a : D.Mark A) (b : D.Mark B), (A →ₐ[R] B) → obj a → obj b
  cart : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (a : D.Mark A) (b : D.Mark B) (f : A →ₐ[R] B), Cartesian f.toRingHom (map a b f)
  id : ∀ {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A) (x : obj a),
      map a a (AlgHom.id R A) x = x
  comp : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
      [Algebra R B] [Algebra R C] (a : D.Mark A) (b : D.Mark B) (c : D.Mark C)
      (f : A →ₐ[R] B) (g : B →ₐ[R] C) (x : obj a),
      map b c g (map a b f x) = map a c (g.comp f) x

variable {D : Atlas R} [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]

namespace Family
variable (F : Family D)

def datum (s : D.Mark S) (p : D.Mark (Pair R S)) (q : D.Mark (Triple R S)) :
    Datum R S (F.obj s) (F.obj p) (F.obj q) where
  fst := F.map s p (first R S)
  snd := F.map s p (second R S)
  diag := F.map p s (fold R S)
  firstTwo := F.map p q (p₁₂ R S)
  outer := F.map p q (p₁₃ R S)
  lastTwo := F.map p q (p₂₃ R S)
  lin₁ := (F.cart _ _ _).lin
  lin₂ := F.cart _ _ _
  linδ := (F.cart _ _ _).lin
  lin₁₂ := (F.cart _ _ _).lin
  lin₁₃ := (F.cart _ _ _).lin
  lin₂₃ := F.cart _ _ _
  diag₁ m := by rw [F.comp,fold_fst,F.id]
  diag₂ m := by rw [F.comp,fold_snd,F.id]
  at₁ m := by rw [F.comp,F.comp,p₁₂_fst,p₁₃_fst]
  at₂ m := by rw [F.comp,F.comp,p₁₂_snd]
  at₃ m := by rw [F.comp,F.comp,p₁₃_snd]

end Family
end Cech

end
end ConjectureE.Gabber
