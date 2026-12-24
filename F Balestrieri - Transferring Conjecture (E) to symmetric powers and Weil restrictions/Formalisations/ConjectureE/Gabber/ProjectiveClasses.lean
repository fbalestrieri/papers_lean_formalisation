import ConjectureE.Gabber.SplitFree
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-! # The additive monoid of isomorphism classes of finite projective modules -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

/-- Small finite projective modules, with no choice of generators. -/
structure FinProj (R : Type) [CommRing R] where
  obj : Type
  [add : AddCommGroup obj]
  [mod : Module R obj]
  [fin : Module.Finite R obj]
  [proj : Projective R obj]

attribute [instance] FinProj.add FinProj.mod FinProj.fin FinProj.proj
instance : CoeSort (FinProj R) Type := ⟨FinProj.obj⟩

abbrev pack (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Projective R M] : FinProj R := ⟨M⟩

namespace FinProj

def iso (A B : FinProj R) : Prop := Nonempty (A ≃ₗ[R] B)

def classes (R : Type) [CommRing R] : Setoid (FinProj R) where
  r := iso
  iseqv := ⟨fun _ => ⟨.refl _ _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

def sum (A B : FinProj R) := pack R (A × B)
def tensor (A B : FinProj R) := pack R (A ⊗[R] B)

theorem isoSum {A B C D : FinProj R} (e : iso A B) (f : iso C D) : iso (A.sum C) (B.sum D) :=
  e.elim fun g => f.elim fun h => ⟨g.prodCongr h⟩

end FinProj

/-- The monoid before group completion. -/
def IsoClass (R : Type) [CommRing R] := Quotient (FinProj.classes R)

namespace IsoClass

def of (A : FinProj R) : IsoClass R := Quotient.mk _ A

theorem of_eq_iff (A B : FinProj R) : of A = of B ↔ FinProj.iso A B :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := FinProj.classes R) h⟩

instance : Add (IsoClass R) := ⟨Quotient.map₂ FinProj.sum fun _ _ e _ _ f => FinProj.isoSum e f⟩
instance : Zero (IsoClass R) := ⟨of (pack R (Fin 0 → R))⟩

instance : AddCommMonoid (IsoClass R) where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro A B C
    exact (of_eq_iff ((A.sum B).sum C) (A.sum (B.sum C))).mpr ⟨.prodAssoc R A B C⟩
  zero_add a := by
    refine Quotient.inductionOn a ?_
    intro A
    exact (of_eq_iff ((pack R (Fin 0 → R)).sum A) A).mpr ⟨LinearEquiv.uniqueProd⟩
  add_zero a := by
    refine Quotient.inductionOn a ?_
    intro A
    exact (of_eq_iff (A.sum (pack R (Fin 0 → R))) A).mpr ⟨LinearEquiv.prodUnique⟩
  add_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro A B
    exact (of_eq_iff (A.sum B) (B.sum A)).mpr ⟨.prodComm R A B⟩
  nsmul := nsmulRec

end IsoClass

abbrev KZero (R : Type) [CommRing R] := Algebra.GrothendieckAddGroup (IsoClass R)

namespace KZero

def cl (A : FinProj R) : KZero R := Algebra.GrothendieckAddGroup.of (IsoClass.of A)

theorem congr {A B : FinProj R} (e : A ≃ₗ[R] B) : cl A = cl B :=
  congrArg Algebra.GrothendieckAddGroup.of ((IsoClass.of_eq_iff _ _).mpr ⟨e⟩)

theorem cl_sum (A B : FinProj R) : cl (A.sum B) = cl A + cl B :=
  map_add Algebra.GrothendieckAddGroup.of (IsoClass.of A) (IsoClass.of B)

theorem is_difference (x : KZero R) : ∃ A B : FinProj R, x = cl A - cl B := by
  induction x using AddLocalization.ind with
  | H y =>
    obtain ⟨a,⟨b,hb⟩⟩ := y
    induction a using Quotient.inductionOn with
    | _ A =>
      induction b using Quotient.inductionOn with
      | _ B =>
        refine ⟨A,B,?_⟩
        change AddLocalization.mk (IsoClass.of A) ⟨IsoClass.of B,_⟩ =
          AddLocalization.mk (IsoClass.of A) 0 - AddLocalization.mk (IsoClass.of B) 0
        rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
        simp

theorem stable {A B : FinProj R} (h : cl A = cl B) :
    ∃ C : FinProj R, Nonempty ((A × C) ≃ₗ[R] (B × C)) := by
  change AddLocalization.mk (S := ⊤) (IsoClass.of A) 0 = AddLocalization.mk (IsoClass.of B) 0 at h
  obtain ⟨⟨c,_⟩,hc⟩ := AddLocalization.r_iff_exists.mp (AddLocalization.mk_eq_mk_iff.mp h)
  change c + (0 + IsoClass.of A) = c + (0 + IsoClass.of B) at hc
  rw [zero_add,zero_add,add_comm c,add_comm c] at hc
  induction c using Quotient.inductionOn with
  | _ C => exact ⟨C,(IsoClass.of_eq_iff (A.sum C) (B.sum C)).mp hc⟩

end KZero

end
end ConjectureE.Gabber
