import ConjectureE.SheafLift.ProjectiveBrauerDescent

/-! # Single-class splitting spaces without a Brauer-surjectivity hypothesis -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE
open SheafLift SheafLift.LowDegree AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

/-- Projective splitting spaces for single Brauer classes. The condition
on the fibres is only imposed over fields splitting the class. -/
def SplittingSpaces (k : Type) [Field k] : Prop :=
  ∀ (Y : Scheme.{0}) (p : Y ⟶ space k), Variety p →
    ∀ c : Brauer.Br Y, ∃ (X : Scheme.{0}) (f : X ⟶ Y),
      Smooth f ∧ ProjectiveOver (f ≫ p) ∧ brauerPullback f c = 0 ∧
        ∀ (F : Type) [Field F] (y : space F ⟶ Y), brauerPullback y c = 0 →
          ∃ d : ℕ, Nonempty (Over.mk (projectiveStructure F d) ≅ Over.mk (pullback.fst y f))

theorem SplittingSpaces.models {k : Type} [Field k] [CharZero k] (h : SplittingSpaces k) :
    SplittingModels k := by
  intro Y p hy c
  obtain ⟨X,f,hf,hp,hc,hs⟩ := h Y p hy c
  haveI := hy.smooth
  haveI := hy.proper p
  haveI := hy.geometricallyIntegral
  haveI := hp.proper _
  haveI := IsProper.of_comp f p
  have hF : ProjectiveFibres f := by
    intro L _ _ y
    obtain ⟨d,⟨e⟩⟩ := hs L y (Brauer.fieldBr_zero _ _)
    exact ⟨d,⟨pullbackSymmetry f y ≪≫ (Over.forget _).mapIso e.symm⟩⟩
  exact ⟨{ total := X
           map := f
           projective := hp
           killed := hc
           onto := projective_surjective_over p f hF hp
           split := hs }⟩

end
end ConjectureE
