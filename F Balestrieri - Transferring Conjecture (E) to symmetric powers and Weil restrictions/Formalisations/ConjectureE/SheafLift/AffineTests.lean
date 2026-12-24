import ConjectureE.SheafLift.DefectPullback
import ConjectureE.EtaleScheme.SchemeFibre

/-! # Affine étale tests and units -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

abbrev space (R : Type) [CommRing R] := Spec (.of R)
abbrev gm (R : Type) [CommRing R] := multiplicativeGroup (space R)

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]

theorem etale_spec : Etale (spec (algebraMap R A)) :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap R A))).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

abbrev test : (space R).Etale :=
  MorphismProperty.Over.mk ⊤ (spec (algebraMap R A)) (etale_spec R A)

abbrev overTop : test R A ⟶ Brauer.topTest (space R) :=
  MorphismProperty.Over.homMk (spec (algebraMap R A)) (Category.comp_id _)

abbrev fromTop : Brauer.topTest (space R) ⟶ test R R :=
  MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (Spec.map_id _))

def onUnits : Additive Aˣ ≃+ Sec (gm R) (test R A) :=
  (MulEquiv.toAdditive (Units.mapEquiv
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.toMulEquiv)).trans
    ((unitsSheafIso (space R)).app (op (test R A))).addCommGroupIsoToAddEquiv

abbrev unit (x : Aˣ) := onUnits R A (Additive.ofMul x)

theorem unit_def (x : Aˣ) : unit R A x =
    unitSection (space R) (test R A) (Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom x) := rfl

theorem unit_bijective : Function.Bijective (unit R A) := (onUnits R A).bijective

theorem unit_mul (x y : Aˣ) : unit R A (x*y) = unit R A x + unit R A y :=
  map_add (onUnits R A) (Additive.ofMul x) (Additive.ofMul y)

theorem unit_div (x y : Aˣ) : unit R A (x/y) = unit R A x - unit R A y :=
  map_sub (onUnits R A) (Additive.ofMul x) (Additive.ofMul y)

theorem unit_one : unit R A 1 = 0 := map_zero (onUnits R A)

variable {R A} {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra.Etale R B]
    [Algebra R C] [Algebra.Etale R C]

abbrev arrow (f : A →ₐ[R] B) : test R B ⟶ test R A :=
  MorphismProperty.Over.homMk (spec f.toRingHom) (EtaleScheme.affine_over f)

theorem arrow_surjective (i : test R B ⟶ test R A) : ∃ f : A →ₐ[R] B, arrow f = i := by
  obtain ⟨f,h⟩ := EtaleScheme.affine_map (A := R) i.left (MorphismProperty.Over.w i)
  exact ⟨f,MorphismProperty.Over.Hom.ext h⟩

theorem arrow_injective : Function.Injective (arrow (R := R) (A := A) (B := B)) := by
  intro f g e
  have he : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
    Spec.map_injective (congrArg (fun m => m.left) e)
  exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

theorem arrow_comp (f : B →ₐ[R] C) (g : A →ₐ[R] B) :
    arrow f ≫ arrow g = arrow (f.comp g) :=
  MorphismProperty.Over.Hom.ext (spec_comp _ _)

theorem arrow_id : arrow (AlgHom.id R A) = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (Spec.map_id _)

theorem gamma_unit (f : A →+* B) (x : Aˣ) :
    Units.map (spec f).appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom x) =
    Units.map (Scheme.ΓSpecIso (.of B)).inv.hom.toMonoidHom
      (Units.map f.toMonoidHom x) := by
  apply Units.ext
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm
    (x : A)

theorem res_unit (f : A →ₐ[R] B) (x : Aˣ) :
    res (gm R) (arrow f) (unit R A x) =
      unit R B (Units.map f.toRingHom.toMonoidHom x) := by
  rw [unit_def,unit_def]
  exact (map_unitSection (arrow f) _).trans (congrArg (unitSection _ _) (gamma_unit f.toRingHom x))

omit [Algebra R B] [Algebra.Etale R B] in
theorem pull_unit {S : Type} [CommRing S] [Algebra S B] [Algebra.Etale S B]
    (p : R →+* S) (f : A →+* B) (e : spec f ≫ (test R A).hom = (test S B).hom ≫ spec p)
    (x : Aˣ) :
    pull (spec p) (inverseImageUnits (spec p)) (spec f) e (unit R A x) =
      unit S B (Units.map f.toMonoidHom x) := by
  rw [unit_def,unit_def,pull_units]
  exact congrArg (unitSection _ _) (gamma_unit f x)

end
end ConjectureE.SheafLift
