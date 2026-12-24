import ConjectureE.GeometricCohomology.KummerExtension

/-! # Injectivity away from divisors -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

open ChowFiniteOrder Pic.Frame

/-- A line bundle which is trivial on an open containing every
codimension-one point is trivial on the whole locally factorial
integral scheme. -/
theorem line_injective [IsIntegral Y]
    [∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t)]
    (j : X ⟶ Y) [IsOpenImmersion j] [Nonempty X]
    (hd : ∀ t : Y, CodimOne t → t ∈ Set.range j) :
    Function.Injective (cohomologicalPullback j 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨z, rfl⟩ := Pic.onto c
  obtain ⟨u, hu⟩ := Pic.trivial_of_zero (U := Test j) (z := z) hc
  let A : Pic.Frame z := ⟨Test j, inferInstance, u, hu⟩
  have ha : At (genericMorphism Y) A :=
    through_of_mem (show j (Classical.arbitrary X) ∈ A.domain from Set.mem_range_self _)
  choose P hp using near z
  let r (i : Y) := ratio (through_of_mem (hp i)) ha
  apply (Pic.cls_zero z).mpr
  refine trivial_of_equations (X := Y) (Y := Y) (Category.comp_id (genericMorphism Y)) P hp r
    (fun _ _ => (ratio_div _ _ _).symm) ?_
  intro i t _ ht
  change r i ∈ Regular (X := Y) t
  apply regular_detect (X := Y)
  intro b hb
  exact ratio_regular (Category.comp_id (genericMorphism Y)) _ ha
    ((prime_spec hb).mem_open (P i).test.hom.isOpenMap.isOpen_range ht)
    (hd _ (prime_codim hb))

/-- For second Kummer classes the kernel of restriction can only come
from line bundles trivial on the open. -/
theorem kummer_kernel [IsIntegral Y] [NoetherianSpace Y] [Nonempty X]
    (p : Y ⟶ space k) [Smooth p] (j : X ⟶ Y) [IsOpenImmersion j]
    (hn : 0 < n) (x : H Y n 2) (hx : rootsPullback j n 2 x = 0)
    [Epi (n • 𝟙 (G Y))] :
    ∃ c : Pic.H Y, cohomologicalPullback j 1 c = 0 ∧ Pic.boundary n c = x := by
  haveI := power_epi (j ≫ p) hn
  haveI : ∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t) :=
    Projection.factorial_stalk p
  have hb : kummerBrauer Y n hn x = 0 := by
    apply open_brauer_injective p j
    rw [kummerBrauer_natural, hx, map_zero, map_zero]
  obtain ⟨c, hc⟩ := Pic.of_kernel x (congrArg Subtype.val hb)
  rw [← hc, Pic.boundary_natural, Pic.boundary_zero] at hx
  obtain ⟨d, hd⟩ := hx
  obtain ⟨w, rfl⟩ := line_surjective j d
  refine ⟨c - n • w, by rw [map_sub, hd, map_nsmul, sub_self], ?_⟩
  rw [Pic.boundary_sub, hc, (Pic.boundary_zero _).mpr ⟨w, rfl⟩, sub_zero]

theorem kummer_injective [IsIntegral Y] [NoetherianSpace Y] [Nonempty X]
    (p : Y ⟶ space k) [Smooth p] (j : X ⟶ Y) [IsOpenImmersion j]
    (hd : ∀ t : Y, CodimOne t → t ∈ Set.range j) (hn : 0 < n) :
    Function.Injective (rootsPullback j n 2) := by
  haveI := power_epi p hn
  haveI : ∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t) :=
    Projection.factorial_stalk p
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨c, hc, rfl⟩ := kummer_kernel p j hn x hx
  rw [line_injective j hd (hc.trans (map_zero _).symm)]
  exact (Pic.boundary_zero _).mpr ⟨0, (smul_zero n).symm⟩

end
end ConjectureE.SheafLift.Purity
