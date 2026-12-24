import ConjectureE.Gabber.AwayCartesian

/-! # Restriction of a glued module to one principal open -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {M N P Q : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module T P] [AddCommGroup Q] [Module A Q]

variable [Algebra R S] [Algebra R T] [Algebra R A] [Algebra S A] [Algebra T A]
    [IsScalarTower R S A] [IsScalarTower R T A]

theorem Cartesian.projection (x : R) [IsLocalization.Away x S]
    [IsLocalization.Away (algebraMap R T x) A] {f : M → N} {g : M → P}
    {u : N → Q} {v : P → Q} (hf : LinearOver (algebraMap R S) f)
    (hg : LinearOver (algebraMap R T) g) (hu : LinearOver (algebraMap S A) u)
    (hv : Cartesian (algebraMap T A) v) (comm : ∀ a, u (f a) = v (g a))
    (lift : ∀ b c, u b = v c → ∃ a, f a = b ∧ g a = c)
    (ext : ∀ a b, f a = f b → g a = g b → a = b) :
    Cartesian (algebraMap R S) f := by
  apply of_clear x hf
  · intro b
    obtain ⟨i,c,he⟩ := hv.clear (algebraMap R T x) (u b)
    have h : u (algebraMap R S x ^ i • b) = v c := by
      rw [hu.smul,map_pow,← IsScalarTower.algebraMap_apply R S A,
        IsScalarTower.algebraMap_apply R T A]
      exact he
    obtain ⟨a,ha,_⟩ := lift _ _ h
    exact ⟨i,a,ha.symm⟩
  · intro a b h
    obtain ⟨i,hi⟩ := hv.clear_eq (algebraMap R T x)
      ((comm a).symm.trans ((congrArg u h).trans (comm b)))
    refine ⟨i,ext _ _ ?_ ?_⟩
    · rw [hf.smul,hf.smul,h]
    · rw [hg.smul,hg.smul,map_pow,hi]

end
end ConjectureE.Gabber
