import ConjectureE.SymmetricModels.DiscSquares

/-! # Distinguishing indices compatibly with a second sign involution -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

open PowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem series_zero (F : Type) [Field F] [CharZero F] : CharZero (SeriesField F) :=
  charZero_of_injective_algebraMap (algebraMap F (SeriesField F)).injective

attribute [local instance] series_zero

theorem turn_X [CharZero F] :
    ∃ x : SeriesField F, turn k F x = -x ∧ x ≠ -x := by
  let X₀ := (PowerSeries.X : F⟦X⟧)
  let x := algebraMap F⟦X⟧ (SeriesField F) X₀
  refine ⟨x,?_,?_⟩
  · rw [show turn k F = _ from rfl,show x = _ from rfl]
    unfold turn
    rw [extend_val]
    change algebraMap _ _ (rescale (-1) PowerSeries.X) = -_
    simp [rescale_X,x,X₀]
  intro hx
  have hx0 : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective F⟦X⟧ (SeriesField F))).mpr X_ne_zero
  have h2 : (2 : SeriesField F) * x = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hx
  exact hx0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

def indices (F ι : Type) [Field F] [Fintype ι] (l : ι) : F :=
  ((Fintype.equivFin ι l).val : F)

theorem indices_injective (F ι : Type) [Field F] [CharZero F] [Fintype ι] :
    Function.Injective (indices F ι) :=
  fun _ _ e => (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective e))

theorem codes [CharZero F] (β : Equiv.Perm ι)
    (hβ : β = 1 ∨ ∃ l m, β = Equiv.swap l m ∧ l ≠ m) :
    ∃ w : ι → SeriesField F, Function.Injective w ∧ ∀ l, turn k F (w l) = w (β l) := by
  let c := indices (SeriesField F) ι
  have hc : Function.Injective c := indices_injective _ _
  have fix (l : ι) : turn k F (c l) = c l := map_natCast _ _
  rcases hβ with rfl | ⟨i,j,rfl,hij⟩
  · exact ⟨c,hc,fix⟩
  obtain ⟨x,hx,hne⟩ := turn_X (k := k) (F := F)
  have hc1 (l : ι) : x ≠ c l := fun e => hne (by rw [← hx,e,fix])
  have hc2 (l : ι) : -x ≠ c l := fun e => hne (by
    have H := fix l
    rw [← e,map_neg,hx,neg_neg] at H
    exact H)
  let w (l : ι) := if l = i then x else if l = j then -x else c l
  refine ⟨w,?_,?_⟩
  · intro l m
    unfold w
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> grind
  intro l
  by_cases h : l = i
  · subst l; simp [w,hx,hij.symm]
  by_cases t : l = j
  · subst l; simp [w,hx,hij.symm]
  rw [Equiv.swap_apply_of_ne_of_ne h t]
  simp [w,h,t,fix]

end Arcs
end
end ConjectureE.Symmetric
