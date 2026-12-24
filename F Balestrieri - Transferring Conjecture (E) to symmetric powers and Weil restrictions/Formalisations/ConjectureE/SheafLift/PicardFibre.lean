import ConjectureE.SheafLift.RootTransitions

/-! # Gluing a root of a line bundle from its local equations -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

open UnitChart Divisor ChowFiniteOrder

namespace Frame
variable {z : Rep X} {R : CommRingCat.{0}} {A B C : Frame z}

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {n : ℕ}

theorem glue_root (hn : 0 < n) {P : X → Frame z} (hp : ∀ t, t ∈ (P t).domain)
    (r : X → X.functionFieldˣ)
    (he : ∀ x t, ratio (through_of_mem (hp x)) (through_of_mem (hp t)) = (r x / r t) ^ n) :
    ∃ c : H X, cls z = n • c := by
  obtain ⟨y,hy⟩ := adjust hn hp r he
  have cov : Covers (fun t => toTop (tests P t)) := fun t => ⟨t,hp t⟩
  let d := fun t => atTest (proj (G X)) (tests P t) (y t)
  obtain ⟨a,ha⟩ := glue_cover _ cov d (by
    intro W i j l f _
    obtain ⟨u,hu,_⟩ := hy W ⟨i,l⟩ ⟨j,f⟩
    change res _ l (y i) - res _ f (y j) = UnitChart.unit W u at hu
    unfold d
    rw [← natural,← natural,← sub_eq_zero,← map_sub,hu,UnitChart.unit,proj_zero])
  obtain ⟨w,rfl⟩ := (sections _).surjective a
  let b := fun t => (P t).lift - n • y t
  obtain ⟨x,hx⟩ := glue_cover _ cov b (by
    intro W i j l f _
    obtain ⟨u,hu,e⟩ := hy W ⟨i,l⟩ ⟨j,f⟩
    have H : n • (res _ l (y i) - res _ f (y j)) =
        res (mid (G X)) l (P i).lift - res _ f (P j).lift :=
      (congrArg (n • ·) hu).trans e
    unfold b
    rw [map_sub,map_sub,map_nsmul,map_nsmul]
    rw [smul_sub] at H
    linear_combination (norm := abel) -H)
  have E : atTest (proj (G X)) _ x = value z (Brauer.topTest X) - n • value w _ := by
    apply eq_cover _ cov
    intro i
    have H := ha i
    rw [sections_apply,res_value] at H
    rw [map_sub,map_nsmul,res_value,res_value,H,← natural,hx]
    unfold b d
    rw [map_sub,map_nsmul,(P i).eq]
  refine ⟨cls w,multiple_iff.mpr ⟨x,?_⟩⟩
  intro U
  rw [onTest,natural,E,map_sub,map_nsmul,res_value,res_value]

variable [IsIntegral Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    {f : X ⟶ Y} [Flat f] [IsDominant f] [IntegralOverDivisors f]
    {s : Y ⟶ X} {v : S ⟶ X} {a : S ⟶ Spec Y.functionField}
    (sq : IsPullback v a f (genericMorphism Y))

include sq in
theorem divisible (hs : s ≫ f = 𝟙 Y) (hn : 0 < n) (c : H X)
    (hz : cohomologicalPullback s 1 c = 0)
    (he : ∃ t, cohomologicalPullback v 1 c = n • t) : ∃ t, c = n • t := by
  obtain ⟨z,rfl⟩ := onto c
  choose P hp using near z
  obtain ⟨D,h,e⟩ := divisible_equations sq hs hn hz he hp
  obtain ⟨Q,hq,b,hb⟩ := remove_units hp D h e
  exact glue_root hn hq b hb

end Frame

end
end ConjectureE.SheafLift.Pic
