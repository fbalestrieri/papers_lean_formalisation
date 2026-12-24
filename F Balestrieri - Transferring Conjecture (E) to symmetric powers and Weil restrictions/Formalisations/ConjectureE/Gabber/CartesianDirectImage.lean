import ConjectureE.Gabber.AffineTwistedBundle

/-! # Affine direct image and extension of scalars on cartesian squares -/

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

namespace Direct

def along (i : R →+* A) (M : ModObj A) : ModObj R := by
  letI := Module.compHom M.obj i
  exact mods R M.obj

theorem cartesian {i : R →+* A} {j : S →+* B} {u : R →+* S} {v : A →+* B}
    (sq : IsPullback (spec v) (spec j) (spec i) (spec u))
    {M : ModObj A} {N : ModObj B} {g : M → N} (h : Cartesian v g) :
    Cartesian u (show along i M → along j N from g) := by
  have po := EtaleLine.pushout_of_spec (a := CommRingCat.ofHom i) (b := CommRingCat.ofHom u)
    (f := CommRingCat.ofHom v) (g := CommRingCat.ofHom j) sq
  have eq : v.comp i = j.comp u := congrArg CommRingCat.Hom.hom po.w
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := u.toAlgebra
  letI := v.toAlgebra
  letI := (j.comp u).toAlgebra
  haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' eq.symm
  haveI : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp po.flip
  letI := Module.compHom M.obj i
  letI := Module.compHom N.obj j
  haveI : IsScalarTower R A M.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower S B N.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨e,he⟩ := Cartesian.pushout_equiv (R := R) (S := S) (A := A) (B := B) h
  have hg : LinearOver u g := by
    refine ⟨h.lin.add,fun a m => ?_⟩
    change g (i a • m) = j (u a) • g m
    rw [h.lin.smul]
    exact congrArg (· • g m) (DFunLike.congr_fun eq a)
  letI := Module.compHom N.obj u
  haveI : IsScalarTower R S N.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hb : IsBaseChange S hg.linear := by
    refine IsBaseChange.of_equiv e (fun x => ?_)
    rw [he,map_one,one_smul]
    rfl
  exact ⟨hg,hb⟩

end Direct

end Twist

end
end ConjectureE.Gabber
