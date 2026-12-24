import ConjectureE.SheafLift.SpreadAffine
import ConjectureE.SheafLift.RootSections

/-! # Étale charts with a chosen model over a finite field extension -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {E F : Level k}

abbrev geometricSpace (p : X ⟶ space k) := scalarExtension (AlgebraicClosure k) p
abbrev geometricProjection (p : X ⟶ space k) := extensionProjection (AlgebraicClosure k) p
abbrev geometricStructure (p : X ⟶ space k) := extensionStructure (AlgebraicClosure k) p

theorem app_injective (a : Y ⟶ X) [Flat a] [Surjective a] :
    Function.Injective a.appTop.hom := by
  haveI := Flat.epi_of_flat_of_surjective a
  exact ConcreteCategory.injective_of_mono_of_preservesPullback (Scheme.Γ.map a.op)

theorem omega_surjective (E : Level k) : Surjective (toOmega E) :=
  ⟨fun _ => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ _⟩⟩

theorem omega_flat (E : Level k) : Flat (toOmega E) :=
  (HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom (algebraMap E (AlgebraicClosure k)))).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

structure ChartAt (p : X ⟶ space k) (E : Level k) where
  T : X.Etale
  a : T.left ⟶ space E
  field : T.hom ≫ p = a ≫ fieldExtensionMap E
  V : (geometricSpace p).Etale
  g : V.left ⟶ T.left
  cross : g ≫ T.hom = V.hom ≫ geometricProjection p
  cart : IsPullback g (V.hom ≫ geometricStructure p) a (toOmega E)

namespace ChartAt
variable (C : ChartAt p E)

abbrev proj (C : ChartAt p E) : C.T ⟶ baseTest p E :=
  MorphismProperty.Over.homMk (pullback.lift C.T.hom C.a C.field) (pullback.lift_fst ..)

theorem proj_snd : C.proj.left ≫ extensionStructure E p = C.a := pullback.lift_snd ..

theorem cross_level : C.g ≫ C.proj.left = C.V.hom ≫ toLevel p E := by
  apply pullback.hom_ext
  · change _ ≫ (baseTest p E).hom = _ ≫ (baseTest p E).hom
    rw [Category.assoc,Category.assoc,MorphismProperty.Over.w,level_fst,C.cross]
  · change _ ≫ extensionStructure E p = _ ≫ extensionStructure E p
    rw [Category.assoc,Category.assoc,C.proj_snd,scalarMap_snd,← Category.assoc]
    exact C.cart.w

theorem level_cart : IsPullback C.g C.V.hom C.proj.left (toLevel p E) := by
  apply IsPullback.of_bot _ C.cross_level (scalarMap_square p E.toIntermediateField.val)
  rw [C.proj_snd]
  exact C.cart

instance surj : Surjective C.g :=
  MorphismProperty.of_isPullback (P := @Surjective) C.cart.flip (omega_surjective _)

instance flat : Flat C.g :=
  MorphismProperty.of_isPullback (P := @Flat) C.cart.flip (omega_flat _)

instance affine : IsAffineHom C.g :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) C.cart.flip
    (inferInstanceAs (IsAffineHom (spec (algebraMap E (AlgebraicClosure k)))))

instance ft [LocallyOfFiniteType p] : LocallyOfFiniteType C.a := by
  haveI : LocallyOfFiniteType (C.a ≫ fieldExtensionMap E) := by rw [← C.field]; infer_instance
  exact locallyOfFiniteType_of_comp C.a (fieldExtensionMap (K := k) E)

abbrev map (n : ℕ) := rootsMap n (geometricProjection p) C.g C.cross

theorem injective (n : ℕ) : Function.Injective (C.map n).coeff :=
  root_injective n _ _ _ (app_injective C.g)

def base (p : X ⟶ space k) (E : Level k) : ChartAt p E where
  T := baseTest p E
  a := extensionStructure E p
  field := pullback.condition
  V := Brauer.topTest _
  g := toLevel p E
  cross := (level_fst p E).trans (Category.id_comp _).symm
  cart := by
    change IsPullback _ (𝟙 _ ≫ _) _ _
    rw [Category.id_comp]
    exact scalarMap_square p E.toIntermediateField.val

def fromArrow {T : X.Etale} {V : (geometricSpace p).Etale} (a : T ⟶ baseTest p E)
    (g : V.left ⟶ T.left) (sq : IsPullback g V.hom a.left (toLevel p E)) : ChartAt p E where
  T := T
  a := a.left ≫ extensionStructure E p
  field := by
    rw [← MorphismProperty.Over.w a,Category.assoc,Category.assoc]
    exact congrArg (a.left ≫ ·) pullback.condition
  V := V
  g := g
  cross := by
    rw [← MorphismProperty.Over.w a,← Category.assoc,sq.w,Category.assoc,level_fst]
  cart := sq.paste_vert (scalarMap_square p E.toIntermediateField.val)

def above {T : X.Etale} (a : T ⟶ baseTest p E) : ChartAt p E :=
  haveI : Etale a.left := etale_arrow a
  let V := MorphismProperty.Over.mk ⊤ (pullback.snd a.left (toLevel p E))
    (inferInstance : Etale (pullback.snd _ _))
  fromArrow (V := V) a (pullback.fst _ _) (.of_hasPullback ..)

theorem from_proj {T : X.Etale} {V : (geometricSpace p).Etale} (a : T ⟶ baseTest p E)
    (g : V.left ⟶ T.left) (sq : IsPullback g V.hom a.left (toLevel p E)) :
    (fromArrow a g sq).proj = a := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (MorphismProperty.Over.w (fromArrow a g sq).proj).trans (MorphismProperty.Over.w a).symm
  · exact (fromArrow a g sq).proj_snd

theorem above_proj {T : X.Etale} (a : T ⟶ baseTest p E) :
    (above a).proj = a := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (MorphismProperty.Over.w (above a).proj).trans (MorphismProperty.Over.w a).symm
  · exact (above a).proj_snd

end ChartAt

end
end ConjectureE.SheafLift
