import ConjectureE.GeometricCohomology.CocyclesOnTests

/-! # Pasting representatives on two open subsets -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open Pic
variable (U V : X.Etale) [IsOpenImmersion U.hom] [IsOpenImmersion V.hom]
    {A B : Ab X}

theorem glue_pair (hc : ∀ x : X, x ∈ Set.range U.hom ∨ x ∈ Set.range V.hom)
    (u : Sec A U) (v : Sec A V)
    (he : res A (Pic.fst U V) u = res A (Pic.snd U V) v) :
    ∃ z : integers X ⟶ A, value z U = u ∧ value z V = v := by
  let T (b : Bool) : X.Etale := if b then U else V
  let α (b : Bool) := toTop (T b)
  have h : Covers α := by
    intro x
    rcases hc x with H | H
    · exact ⟨true, H⟩
    · exact ⟨false, H⟩
  let w : ∀ b, Sec A (T b) := fun b => by cases b; exact v; exact u
  have E {D : X.Etale} (a : D ⟶ U) (b : D ⟶ V) :
      res A a u = res A b v := by
    obtain ⟨c⟩ := to_meet a b
    rw [← frame_mono (c ≫ Pic.fst U V) a, ← frame_mono (c ≫ Pic.snd U V) b,
      ← res_comp, ← res_comp, he]
  obtain ⟨x, hx⟩ := glue_cover α h w (by
    intro D i j a b _
    cases i <;> cases j
    · exact congrArg (fun m => res A m v) (frame_mono (V := V) a b)
    · exact (E b a).symm
    · exact E a b
    · exact congrArg (fun m => res A m u) (frame_mono (V := U) a b))
  obtain ⟨z, rfl⟩ := (sections _).surjective x
  refine ⟨z, ?_, ?_⟩
  · have H := hx true
    rw [sections_apply, res_value] at H
    exact H
  · have H := hx false
    rw [sections_apply, res_value] at H
    exact H

/-- Only one representative needs adjustment. This asymmetric version
also preserves a fixed trivialisation on the first patch. -/
theorem adjust_pair (f : mid A ⟶ B)
    (hc : ∀ x : X, x ∈ Set.range U.hom ∨ x ∈ Set.range V.hom)
    (u : Sec B U) (v : Sec B V)
    (b : Sec (mid A) (Meet U V))
    (he : atTest f (Meet U V) b = res _ (Pic.fst U V) u - res _ (Pic.snd U V) v) :
    ∃ (z : integers X ⟶ B) (t : Sec (mid A) V),
      value z U = u ∧ value z V = v + atTest f V t := by
  haveI : IsOpenImmersion (Pic.snd U V).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (meet_square U V) inferInstance
  obtain ⟨t, ht⟩ := Support.extend_mid (Pic.snd U V) b
  obtain ⟨z, hu, hv⟩ := glue_pair U V hc u (v + atTest f V t)
    (by rw [map_add, ← natural, ht, he, add_sub_cancel])
  exact ⟨z, t, hu, hv⟩

end
end ConjectureE.SheafLift.SliceTest
