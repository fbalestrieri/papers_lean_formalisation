import ConjectureE.SheafLift.KummerSplitting

/-! # Comparing Kummer cochains through the field of definition -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt

abbrev atField (C : ChartAt p E) : (scalarExtension E p).Etale :=
  MorphismProperty.Over.mk ⊤ C.proj.left (etale_arrow C.proj)

def Arrow.atField (a : Arrow D C) : D.atField ⟶ C.atField :=
  MorphismProperty.Over.homMk a.low.left (congrArg (fun m => m.left) a.level)

theorem atField_w (C : ChartAt p E) :
    𝟙 C.T.left ≫ C.T.hom = C.atField.hom ≫ extensionProjection E p :=
  (Category.id_comp _).trans (MorphismProperty.Over.w C.proj).symm

abbrev throughField (C : ChartAt p E) (n : ℕ) :=
  (rootsMap n (toLevel p E) (T := C.atField) (V := C.V) C.g C.cross_level).comp
    (rootsMap n (extensionProjection E p) (V := C.atField) (T := C.T) (𝟙 _) C.atField_w)

theorem through_coeff (C : ChartAt p E) (x : Sec (mu X n) C.T) :
    (C.throughField n).coeff x = (C.map n).coeff x := by
  apply rootUnit_injective n
  apply Units.ext
  unfold throughField ChartAt.map
  simp only [ChainMap.comp,AddMonoidHom.comp_apply,rootUnit_pull,Units.coe_map]
  simp

theorem Arrow.through (a : Arrow D C) (n : ℕ) :
    (D.throughField n).Square (C.throughField n) a.low a.high := by
  apply ChainMap.Square.comp (b := a.atField)
  · apply rootsSquare
    rw [Category.id_comp,Category.comp_id]
    rfl
  · exact rootsSquare _ _ _ _ _ _ _ _ a.w

theorem field_identity (p : X ⟶ space k) (E : Level k) :
    𝟙 (scalarExtension E p) ≫ (baseTest p E).hom =
      (Brauer.topTest (scalarExtension E p)).hom ≫ extensionProjection E p := rfl

abbrev onField (p : X ⟶ space k) (E : Level k) (n : ℕ) :
    atLevel p (nextObj (mu X n)) E →+ global (nextObj (mu (scalarExtension E p) n)) :=
  nextRoot n (extensionProjection E p) (V := Brauer.topTest _) (T := baseTest p E)
    (𝟙 _) (field_identity p E)

theorem through_proj (y : Sec (mid (mu X n)) C.T) (z : atLevel p (nextObj (mu X n)) E)
    (hy : atTest (SheafLift.proj _) _ y = res _ C.proj z) :
    atTest (SheafLift.proj _) _ ((C.throughField n).zero y) =
      res _ C.terminal.high (globalNext n (toLevel p E) (onField p E n z)) := by
  have he : 𝟙 C.T.left ≫ C.proj.left = (toTop C.atField).left ≫ 𝟙 (scalarExtension E p) :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  have hw : toLevel p E ≫ (Brauer.topTest (scalarExtension E p)).hom =
      (Brauer.topTest (geometricSpace p)).hom ≫ toLevel p E :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have hb : C.g ≫ (toTop C.atField).left = C.terminal.high.left ≫ toLevel p E := C.cross_level
  have e := nextRoot_nat n (extensionProjection E p) _ C.atField_w _ (field_identity p E)
    C.proj (toTop C.atField) he z
  have e' := nextRoot_nat n (toLevel p E) _ C.cross_level _ hw
    (toTop C.atField) C.terminal.high hb (onField p E n z)
  unfold throughField
  rw [ChainMap.comp,AddMonoidHom.comp_apply,← nextRoot_proj,← nextRoot_proj,hy]
  exact (congrArg (nextRoot n (toLevel p E) (T := C.atField) (V := C.V) C.g C.cross_level) e).trans e'

end ChartAt

end
end ConjectureE.SheafLift
