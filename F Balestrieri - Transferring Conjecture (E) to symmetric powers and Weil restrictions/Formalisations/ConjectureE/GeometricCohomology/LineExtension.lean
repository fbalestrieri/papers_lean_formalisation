import ConjectureE.GeometricCohomology.MaximalExtension
import ConjectureE.GeometricCohomology.TrivialNear

/-! # Extension of line bundles from arbitrary opens on locally factorial schemes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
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

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

/-- Local extension to the union with a suitable neighbourhood. -/
theorem line_step [IsIntegral Y] [NoetherianSpace Y] [Nonempty X]
    (j : X ⟶ Y) [IsOpenImmersion j] (c : Pic.H X) (y : Y)
    [UniqueFactorizationMonoid (Y.presheaf.stalk y)] :
    ∃ (T : Scheme.{0}) (a : X ⟶ T) (e : T ⟶ Y) (d : Pic.H T),
      IsOpenImmersion e ∧ a ≫ e = j ∧ cohomologicalPullback a 1 d = c ∧
        y ∈ Set.range e := by
  obtain ⟨z, rfl⟩ := Pic.onto c
  obtain ⟨g, hg⟩ := flat_lift j
  obtain ⟨V, hy, hv⟩ := Pic.Frame.trivial_near hg z y
  obtain ⟨T, a, b, e, ha, hb, he, ea, eb, hc⟩ := union_opens j V.ι
  let U := Test a
  let W := Test b
  have H := Pic.meet_square U W
  have hh : Set.range ((localTest (Pic.fst U W)).hom ≫ j) ⊆ V := by
    change Set.range ((Pic.fst U W).left ≫ j) ⊆ _
    have h : (Pic.fst U W).left ≫ a = (Pic.snd U W).left ≫ b := H.w
    rw [← ea, ← Category.assoc, h, Category.assoc, eb, ← V.range_ι]
    rintro _ ⟨t, rfl⟩
    exact ⟨(Pic.snd U W).left t,rfl⟩
  obtain ⟨d, hd⟩ := glue_line U W hc z (hv _ hh)
  exact ⟨T, a, e, d, he, ea, hd, b ⟨y,hy⟩, congrArg (fun u : (V : Scheme.{0}) ⟶ Y =>
    u ⟨y,hy⟩) eb⟩

/-- Every étale H¹ class of units on a nonempty open of a locally
factorial integral Noetherian scheme extends to the whole scheme. -/
theorem line_surjective [IsIntegral Y] [NoetherianSpace Y]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    [Nonempty X] (j : X ⟶ Y) [IsOpenImmersion j] :
    Function.Surjective (cohomologicalPullback j 1) := by
  intro c
  let P {T : Scheme.{0}} (f : T ⟶ Y) :=
    ∃ (i : X ⟶ T) (d : Pic.H T), i ≫ f = j ∧ cohomologicalPullback i 1 d = c
  have H : P j := ⟨𝟙 _, c, Category.id_comp _, cohomologicalPullback_id _ _ _⟩
  have hex : ∃ (T : Scheme.{0}) (f : T ⟶ Y), IsIso f ∧ P f := by
    apply maximal_extension @P j H
    intro T f hf h y
    obtain ⟨i, d, hi, hd⟩ := h
    haveI : Nonempty T := Nonempty.map i inferInstance
    obtain ⟨T', a, e, b, he, ea, hb, hy⟩ := line_step f d y
    refine ⟨T', e, he, ⟨i ≫ a, b, by rw [Category.assoc, ea, hi],
      by rw [cohomologicalPullback_comp, hb, hd]⟩, ?_, hy⟩
    rw [← ea]
    rintro _ ⟨t, rfl⟩
    exact ⟨a t,rfl⟩
  obtain ⟨T, f, hf, i, d, hi, hd⟩ := hex
  refine ⟨cohomologicalPullback (inv f) 1 d, ?_⟩
  rw [← cohomologicalPullback_comp, ← hi, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id, hd]

end
end ConjectureE.SheafLift.Purity
