import ConjectureE.SheafLift.GenericSplitting

/-! # Principal opens of affine étale tests -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A B E : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing E]
    [Algebra R A] [Algebra R B] [Algebra R E]

abbrev loc (R : Type) [CommRing R] [Algebra R A] (x : A) :=
  incl R A (Localization.Away x)

def through {x : A} (f : A →ₐ[R] B) (h : IsUnit (f x)) :
    Localization.Away x →ₐ[R] B where
  __ := IsLocalization.Away.lift x (g := f.toRingHom) h
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R A (Localization.Away x)]
    exact (IsLocalization.Away.lift_eq x (g := f.toRingHom) h _).trans (f.commutes r)

theorem through_loc {x : A} (f : A →ₐ[R] B) (h : IsUnit (f x)) :
    (through f h).comp (loc R x) = f :=
  AlgHom.ext fun p => IsLocalization.Away.lift_eq x (g := f.toRingHom) h p

theorem loc_unique {x : A} (f g : Localization.Away x →ₐ[R] B)
    (h : f.comp (loc R x) = g.comp (loc R x)) : f = g := by
  have he : f.toRingHom = g.toRingHom :=
    IsLocalization.ringHom_ext (.powers x) (congrArg (fun m => m.toRingHom) h)
  exact AlgHom.ext fun y => DFunLike.congr_fun he y

theorem loc_unit (R : Type) [CommRing R] [Algebra R A] (x : A) :
    IsUnit (loc R x x) := IsLocalization.Away.algebraMap_isUnit x

def onBasic (f : A →ₐ[R] B) (x : A) :
    Localization.Away x →ₐ[R] Localization.Away (f x) :=
  through ((loc R (f x)).comp f) (x := x) (loc_unit R (f x))

theorem onBasic_loc (f : A →ₐ[R] B) (x : A) :
    (onBasic f x).comp (loc R x) = (loc R (f x)).comp f := through_loc _ _

variable [Algebra.Etale R A] [Algebra.Etale R B] [Algebra.Etale R E]

theorem loc_mono (R : Type) [CommRing R] [Algebra R A] [Algebra.Etale R A] (x : A) :
    Mono (arrow (loc R x)) := by
  haveI : IsOpenImmersion (arrow (loc R x)).left :=
    IsOpenImmersion.of_isLocalization x
  constructor
  intro V a b he
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono (arrow (loc R x)).left).mp (congrArg (fun m => m.left) he)

theorem extend_test {I : Ab (space R)} [Injective I] {x : A}
    (a : Sec I (test R (Localization.Away x))) :
    ∃ b : Sec I (test R A), res I (arrow (loc R x)) b = a := by
  haveI := injective_underlying I
  haveI := loc_mono R x
  exact extend (I := I.obj) (arrow (loc R x)) a

theorem generic_first [IsDomain A] (z : Sec (nextObj (gm R)) (test R A)) :
    ∃ x : A, x ≠ 0 ∧ ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra.Etale R T]
      (f : A →ₐ[R] T), IsUnit (f x) →
        ∃ y : Sec (mid (gm R)) (test R T), atTest (proj (gm R)) _ y = res _ (arrow f) z := by
  obtain ⟨x,hx,h⟩ := generic_lift z
  refine ⟨x,hx,fun T _ _ _ f hf => ?_⟩
  letI : Algebra A T := f.toRingHom.toAlgebra
  haveI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact h T hf

omit [Algebra.Etale R A] [Algebra.Etale R B] [Algebra.Etale R E] in
theorem onBasic_comp (f : A →ₐ[R] B) (g : B →ₐ[R] E) (x : A) :
    (onBasic g (f x)).comp (onBasic f x) = onBasic (g.comp f) x := by
  apply loc_unique
  rw [AlgHom.comp_assoc,onBasic_loc,← AlgHom.comp_assoc,onBasic_loc,onBasic_loc,AlgHom.comp_assoc]
  rfl

variable {N : Ab (space R)} {x : A}

def Agree (f : A →ₐ[R] B) (s : Sec N (test R (Localization.Away x))) (t : Sec N (test R B)) :
    Prop :=
  res N (arrow (loc R (f x))) t = res N (arrow (onBasic f x)) s

theorem Agree.compare {f : A →ₐ[R] B} {s : Sec N (test R (Localization.Away x))}
    {t : Sec N (test R B)} (h : Agree f s t)
    (u : B →ₐ[R] E) (v : Localization.Away x →ₐ[R] E) (e : u.comp f = v.comp (loc R x)) :
    res N (arrow u) t = res N (arrow v) s := by
  have hu : IsUnit (u (f x)) := by
    rw [show u (f x) = v (loc R x x) from DFunLike.congr_fun e x]
    exact (loc_unit _ _).map _
  let w := through u hu
  have he : w.comp (onBasic f x) = v := by
    apply loc_unique
    rw [AlgHom.comp_assoc,onBasic_loc,← AlgHom.comp_assoc,through_loc,e]
  have eq := congrArg (res N (arrow w)) h
  change res N (arrow w) (res N (arrow (loc R (f x))) t) =
    res N (arrow w) (res N (arrow (onBasic f x)) s) at eq
  rwa [res_comp,res_comp,arrow_comp,arrow_comp,he,through_loc] at eq

theorem agree_self (s : Sec N (test R (Localization.Away x))) :
    Agree (loc R x) s s := by
  have he : loc R (loc R x x) = onBasic (loc R x) x := by
    apply loc_unique
    rw [onBasic_loc]
  exact congrArg (fun m => res N (arrow m) s) he

end
end ConjectureE.SheafLift
