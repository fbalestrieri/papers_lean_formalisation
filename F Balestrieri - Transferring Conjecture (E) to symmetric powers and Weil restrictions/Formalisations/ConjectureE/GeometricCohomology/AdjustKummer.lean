import ConjectureE.GeometricCohomology.LineExtension

/-! # Lifting local Brauer extension to Kummer classes -/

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

open ChowFiniteOrder
variable [IsIntegral Y] [NoetherianSpace Y] [Nonempty X]
    (p : Y ⟶ space k) [Smooth p] (i : X ⟶ Y) [IsOpenImmersion i]

include p in
theorem adjust_line (hn : 0 < n) (x : H X n 2) (y : H Y n 2)
    (h : kummerBrauer X n hn x = kummerBrauer X n hn (rootsPullback i n 2 y)) :
    ∃ c : H Y n 2, rootsPullback i n 2 c = x := by
  haveI := power_epi p hn
  haveI := power_epi (i ≫ p) hn
  haveI : ∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t) :=
    Projection.factorial_stalk p
  have h₀ : kummerBrauer X n hn (x - rootsPullback i n 2 y) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨l, hl⟩ := Pic.of_kernel (x - rootsPullback i n 2 y) (congrArg Subtype.val h₀)
  obtain ⟨u, rfl⟩ := line_surjective i l
  exact ⟨Pic.boundary n u + y, by rw [map_add, Pic.boundary_natural, hl, sub_add_cancel]⟩

include p in
/-- Agreement of the Brauer images on any nonempty open suffices to
adjust one Kummer class and arrange agreement on the entire overlap. -/
theorem compare_dense (hn : 0 < n) (x : H X n 2) (y : H Y n 2)
    [Nonempty S] (v : S ⟶ X) [IsOpenImmersion v]
    (h : kummerBrauer S n hn (rootsPullback v n 2 x) =
      kummerBrauer S n hn (rootsPullback (v ≫ i) n 2 y)) :
    ∃ c : H Y n 2, rootsPullback i n 2 c = x := by
  haveI := isIntegral_of_isOpenImmersion i
  apply adjust_line p i hn x y
  apply open_brauer_injective (i ≫ p) v
  rwa [kummerBrauer_natural, kummerBrauer_natural, ← AddMonoidHom.comp_apply
    (rootsPullback v n 2), ← rootsPullback_comp]

omit [Nonempty X] in
include p in
theorem glue_brauer {Z : Scheme.{0}} (f : X ⟶ Z) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g]
    (hc : ∀ z : Z, z ∈ Set.range f ∨ z ∈ Set.range g)
    (hn : 0 < n) (x : H X n 2) (y : H Y n 2)
    [Nonempty S] (v : S ⟶ X) [IsOpenImmersion v] (w : S ⟶ Y)
    (e : v ≫ f = w ≫ g)
    (h : kummerBrauer S n hn (rootsPullback v n 2 x) =
      kummerBrauer S n hn (rootsPullback w n 2 y)) :
    ∃ c : H Z n 2, rootsPullback f n 2 c = x := by
  let U := Test f
  let W := Test g
  let a := (Pic.fst U W).left
  let b := (Pic.snd U W).left
  have sq : IsPullback a b f g := Pic.meet_square U W
  let l := sq.lift v w e
  have ea : l ≫ a = v := sq.lift_fst ..
  have eb : l ≫ b = w := sq.lift_snd ..
  haveI : IsOpenImmersion a := MorphismProperty.of_isPullback sq.flip inferInstance
  haveI : IsOpenImmersion b := MorphismProperty.of_isPullback sq inferInstance
  haveI : IsOpenImmersion (l ≫ a) := by rw [ea]; infer_instance
  haveI := IsOpenImmersion.of_comp l a
  haveI : Nonempty (Pic.Meet U W).left := Nonempty.map l inferInstance
  obtain ⟨y', hy⟩ := compare_dense p b hn (rootsPullback a n 2 x) y l
    (by rw [← AddMonoidHom.comp_apply (rootsPullback l n 2), ← rootsPullback_comp, ea, eb]; exact h)
  obtain ⟨c, h₁, _⟩ := glue_second U W hc x y' hy.symm
  exact ⟨c, h₁⟩

end
end ConjectureE.SheafLift.Purity
