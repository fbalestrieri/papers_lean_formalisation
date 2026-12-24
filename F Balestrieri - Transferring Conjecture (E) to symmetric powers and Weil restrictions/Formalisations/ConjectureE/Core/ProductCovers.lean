import ConjectureE.CoverDescent.RationalFibre

/-! # The finite-cover argument for proper products and Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ZeroCycles AuxiliaryProduct
namespace ConjectureE
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace TrivialCovers

variable {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    {X Y : Scheme.{0}} (s : Y ⟶ Spec (.of L)) (f : X ⟶ Y)

theorem fibration [Smooth s] [IsProper s] [GeometricallyIntegral s]
    [Smooth f] [IsProper f] [GeometricallyIntegral f] (base : TrivialCovers Y)
    (fibres : ∀ y : Spec (.of L) ⟶ Y, y ≫ s = 𝟙 _ → TrivialCovers (pullback f y)) :
    TrivialCovers X := by
  intro T a ht ha et
  obtain ⟨B,b,j,hB,hb,eb,sq⟩ := CoverDescent.descent L X Y s f inferInstance
    inferInstance inferInstance
    inferInstance inferInstance inferInstance fibres T a ht ha et
  haveI := base B b hB hb eb
  exact sq.isIso_snd_of_isIso

theorem binary [Smooth s] [IsProper s] [GeometricallyIntegral s]
    (r : X ⟶ Spec (.of L)) [Smooth r] [IsProper r] [GeometricallyIntegral r]
    (hy : TrivialCovers Y) (hx : TrivialCovers X) :
    TrivialCovers (pullback s r) := by
  apply fibration s (pullback.fst s r) hy
  intro y h
  have sq := (IsPullback.of_hasPullback (pullback.fst s r) y).paste_horiz
    (IsPullback.of_hasPullback s r).flip
  haveI : IsIso (y ≫ s) := by rw [h]; infer_instance
  haveI := sq.isIso_fst_of_isIso
  exact of_iso (pullback.fst (pullback.fst s r) y ≫ pullback.snd s r) hx

end TrivialCovers

end
end ConjectureE
