import ConjectureE.Gabber.TwistedCopies

/-! # Trivialisations compatible with every change of test -/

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

def copies_copies (i j : ℕ) : ((F.copies i).copies j).Iso (F.copies (i*j)) where
  app _ :=
    { toFun := fun x k => x (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
      invFun := fun y b a => y (finProdFinEquiv (a,b))
      left_inv := fun x => by funext b a; simp
      right_inv := fun y => funext fun k => congrArg y (finProdFinEquiv.apply_symm_apply k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  natural _ _ := rfl

def HasBasis (m : ℕ) : Prop := Nonempty (F.Iso (standard z W m))

variable {F H J}

theorem HasBasis.restrict (h : F.HasBasis m) (i : V ≤ W) : (F.restrict i).HasBasis m :=
  h.elim fun e => ⟨e.restrict i⟩

theorem HasBasis.of_iso (h : H.HasBasis m) (e : F.Iso H) : F.HasBasis m :=
  h.elim fun j => ⟨e.trans j⟩

theorem HasBasis.copies (h : F.HasBasis m) (l : ℕ) : (F.copies l).HasBasis (m*l) :=
  h.elim fun e => ⟨(e.copies l).trans ((scalars z W).copies_copies m l)⟩

theorem HasBasis.tensor (h : F.HasBasis m) (k : H.HasBasis l) :
    (F.tensor H).HasBasis (m*l) := by
  obtain ⟨i⟩ := k
  exact (h.copies l).of_iso (((Iso.refl F).tensor i).trans (F.tensor_standard l))

theorem HasBasis.power (h : F.HasBasis m) (d : ℕ) : (F.power d).HasBasis (m^d) := by
  induction d with
  | zero => rw [pow_zero]; exact ⟨scalar_standard _ _⟩
  | succ d ih => rw [pow_succ]; exact ih.tensor h

theorem power_basis_restrict (F : Twisted z W r) (d : ℕ) (i : V ≤ W)
    (h : (F.power d).HasBasis m) : ((F.restrict i).power d).HasBasis m := by
  have he : (F.restrict i).power d = (F.power d).restrict i := by
    clear h
    induction d with
    | zero => rfl
    | succ d ih => rw [power,ih]; rfl
  rw [he]
  exact h.restrict i

end Twisted

end Twist

end
end ConjectureE.Gabber
