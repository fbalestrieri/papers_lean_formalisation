import ConjectureE.Gabber.TwoOpenReflection

/-! # Change of rings between principal opens -/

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

namespace OpenPair

variable [Algebra R S] [Algebra R T]

theorem further (x y : R) [IsLocalization.Away x S] [IsLocalization.Away (x*y) T]
    [Algebra S T] [IsScalarTower R S T] :
    IsLocalization.Away (algebraMap R S y) T := by
  let L := Localization.Away (algebraMap R S y)
  let e := IsLocalization.algEquiv (Submonoid.powers (x*y)) L T
  have he : e.toRingEquiv.toRingHom.comp (algebraMap S L) = algebraMap S T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq,← IsScalarTower.algebraMap_eq]
    exact e.toAlgHom.comp_algebraMap
  let v : L ≃ₐ[S] T := { e.toRingEquiv with commutes' := DFunLike.congr_fun he }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers _) v

variable (x y : R)
abbrev Left := Localization.Away x
abbrev Both := Localization.Away (x*y)

def fst : Left x →ₐ[R] Both x y :=
  { IsLocalization.Away.awayToAwayRight x y with
    commutes' := IsLocalization.Away.awayToAwayRight_eq x y }

def snd : Left y →ₐ[R] Both x y :=
  { IsLocalization.Away.awayToAwayLeft y x with
    commutes' := IsLocalization.Away.awayToAwayLeft_eq y x }

theorem fst_local :
    letI := (fst x y).toAlgebra
    IsLocalization.Away (algebraMap R (Left x) y) (Both x y) := by
  letI := (fst x y).toAlgebra
  haveI : IsScalarTower R (Left x) (Both x y) :=
    IsScalarTower.of_algebraMap_eq' (fst x y).comp_algebraMap.symm
  exact further x y

theorem snd_local :
    letI := (snd x y).toAlgebra
    IsLocalization.Away (algebraMap R (Left y) x) (Both x y) := by
  letI := (snd x y).toAlgebra
  haveI : IsScalarTower R (Left y) (Both x y) :=
    IsScalarTower.of_algebraMap_eq' (snd x y).comp_algebraMap.symm
  haveI : IsLocalization.Away (y*x) (Both x y) := by rw [mul_comm y x]; infer_instance
  exact further y x

variable {x y} {u v : A}

def change (f : R →+* A) (e : f x = u) : Left x →+* Left u :=
  IsLocalization.Away.lift x (g := (algebraMap A (Left u)).comp f) (by
    rw [RingHom.comp_apply,e]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem change_comp (f : R →+* A) (e : f x = u) :
    (change f e).comp (algebraMap R (Left x)) = (algebraMap A (Left u)).comp f :=
  IsLocalization.Away.lift_comp _ _

end OpenPair

end
end ConjectureE.Gabber
