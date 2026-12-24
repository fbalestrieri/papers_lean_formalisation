import ConjectureE.Gabber.ModulePresentation

/-! # The universal property of a presentation by marked tests -/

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

namespace Cech
variable {D : Atlas R} [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]

namespace Family
namespace Solution
variable {F : Family D} (E : Solution F) [Algebra.Etale R S] [Module.FaithfullyFlat R S]

omit [Algebra.Etale R S] [Module.FaithfullyFlat R S] in
theorem match_inc (s : D.Mark S) (a : D.Mark A) (x : E.obj) :
    F.Matches (E.inc s x) (E.inc a x) := by
  intro B _ _ b f g
  rw [E.natural,E.natural]

omit [Algebra.Etale R S] in
theorem inj (s : D.Mark S) : Function.Injective (E.inc s) :=
  (E.cart s).injective (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

theorem lift {s : D.Mark S} (y : F.obj s) (h : F.Matches y y) :
    ∃! x : E.obj, E.inc s x = y := by
  obtain ⟨p⟩ := D.refine (B := Pair R S) s
  exact equalizer (E.cart s) (F.cart s p (first R S)).lin (F.cart s p (second R S))
    (fun m => E.match_inc s s m p _ _) y (h p _ _)

variable {L : Type} [AddCommGroup L] [Module T L] {σ : T →+* R}

theorem lift_map (s : D.Mark S) (v : L → F.obj s)
    (hv : Cartesian ((algebraMap R S).comp σ) v)
    (h : ∀ m, F.Matches (v m) (v m)) :
    ∃ u : L → E.obj, Cartesian σ u ∧ ∀ m, E.inc s (u m) = v m := by
  choose u hu using fun m => (E.lift (v m) (h m)).exists
  refine ⟨u,?_,hu⟩
  apply (E.cart s).reflect (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  · constructor
    · intro x y
      apply E.inj s
      rw [(E.cart s).lin.add,hu,hu,hu,hv.lin.add]
    · intro r x
      apply E.inj s
      rw [(E.cart s).lin.smul,hu,hu,hv.lin.smul]
      rfl
  · rw [show E.inc s ∘ u = v from funext hu]
    exact hv

theorem compare (s : D.Mark S)
    (v : ∀ {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A), L → F.obj a)
    (hv : Cartesian ((algebraMap R S).comp σ) (v s))
    (nat : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (a : D.Mark A) (b : D.Mark B) (f : A →ₐ[R] B) (m : L), F.map a b f (v a m) = v b m) :
    ∃ u : L → E.obj, Cartesian σ u ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A) (m : L), E.inc a (u m) = v a m := by
  have hm {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A) (m : L) :
      F.Matches (v s m) (v a m) := by
    intro B _ _ b f g
    rw [nat,nat]
  obtain ⟨u,hu,he⟩ := E.lift_map s (v s) hv (hm s)
  refine ⟨u,hu,?_⟩
  intro A _ _ a m
  have h : F.Matches (v s m) (E.inc a (u m)) := by
    rw [← he]
    exact E.match_inc _ _ _
  exact Matches.unique h (hm a m)

end Solution

end Family
end Cech

end
end ConjectureE.Gabber
