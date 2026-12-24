import ConjectureE.SheafLift.ProjectiveTransitions

/-! # The étale Picard class defined by the ratios of homogeneous coordinates -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor

structure Frames (z : Pic.Rep (P k d)) where
  y : ∀ i, Sec (mid (G (P k d))) (chart k d i)
  eq : ∀ i, atTest (proj (G (P k d))) _ (y i) = value z (chart k d i)

variable {z : Pic.Rep (P k d)}

theorem has_frames [CharZero k] [IsAlgClosed k] (z : Pic.Rep (P k d)) :
    Nonempty (Frames z) := by
  choose v hv using fun i => Pic.trivial_of_zero (U := chart k d i) (z := z)
    (zero_on_chart i (Pic.cls z))
  exact ⟨v,hv⟩

abbrev Frames.frame (D : Frames z) (i : Fin (d+1)) : Pic.Frame z where
  test := chart k d i
  isOpen := chart_open _
  lift := D.y i
  eq := D.eq i

abbrev Frames.atTag (D : Frames z) {V : (P k d).Etale} (a : Tag V) :=
  res (mid (G (P k d))) a.2 (D.y a.1)

def Hyper (D : Frames z) : Prop :=
  ∀ (V : (P k d).Etale) (a b : Tag V),
    D.atTag a - D.atTag b = UnitChart.unit V (transUnit a b)

theorem hyperplane (k : Type) [Field k] (d : ℕ) :
    ∃ (z : Pic.Rep (P k d)) (D : Frames z), Hyper D := by
  let c (V : (P k d).Etale) (a : Tag V) : Sec (mid (G (P k d))) V :=
    UnitChart.unit V (transUnit a (Classical.choice (show Nonempty (Tag V) from ⟨a⟩)))
  have h (V : (P k d).Etale) (a b : Tag V) :
      c V a - c V b = UnitChart.unit V (transUnit a b) := by
    apply sub_eq_iff_eq_add.mpr
    rw [show c V b = UnitChart.unit V _ from rfl,← UnitChart.unit_mul,trans_mul]
  haveI := injective_underlying (mid (G (P k d)))
  obtain ⟨y,hy⟩ := adjust_family (chart k d) (I := (mid (G (P k d))).obj) c
  have e (V : (P k d).Etale) (a b : Tag V) :
      res (mid (G (P k d))) a.2 (y a.1) - res _ b.2 (y b.1) =
        UnitChart.unit V (transUnit a b) := by
    rw [← h]
    apply hy
    intro W l
    change _ = res (mid (G (P k d))) l (c V a - c V b)
    rw [h,h,UnitChart.unit_res,trans_res]
  let x := fun i => atTest (proj (G (P k d))) (chart k d i) (y i)
  obtain ⟨a,ha⟩ := glue_cover _ (chart_cover k d) x (by
    intro W i j l f _
    have E := e W ⟨i,l⟩ ⟨j,f⟩
    change res _ l (y i) - res _ f (y j) = _ at E
    unfold x
    rw [← natural,← natural,← sub_eq_zero,← map_sub,E,UnitChart.unit,proj_zero])
  obtain ⟨w,rfl⟩ := (sections _).surjective a
  refine ⟨w,⟨y,fun i => ?_⟩,e⟩
  have E := ha i
  rw [sections_apply,res_value] at E
  exact E.symm

end
end ConjectureE.SheafLift.Projective
