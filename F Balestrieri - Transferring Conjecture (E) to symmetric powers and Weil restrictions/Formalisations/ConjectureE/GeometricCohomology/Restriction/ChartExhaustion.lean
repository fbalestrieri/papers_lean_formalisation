import ConjectureE.GeometricCohomology.Restriction.LocalFour

/-! # Exhaustion by closed balls in a chart -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

open Metric
open scoped unitInterval
namespace Four
variable {r : ℝ}

def grow (r : ℝ) (t : I) (x : Model) : Model :=
  (1 + (1 - t.val) * r / ‖x‖) • x

theorem grow_norm (hr : 0 ≤ r) (t : I) {x : Model} (hx : x ≠ 0) :
    ‖grow r t x‖ = ‖x‖ + (1 - t.val) * r := by
  have hn := norm_pos_iff.mpr hx
  have he : 0 ≤ (1 - t.val) * r := mul_nonneg (sub_nonneg.mpr t.property.2) hr
  rw [grow,norm_smul,Real.norm_eq_abs,abs_of_nonneg (add_nonneg zero_le_one
    (div_nonneg he hn.le)),add_mul,one_mul,div_mul_cancel₀ _ hn.ne']

theorem grow_one (r : ℝ) (x : Model) : grow r 1 x = x := by simp [grow]

theorem grow_cont {D : Type} [TopologicalSpace D] (r : ℝ) {t : D → I}
    {x : D → Model} (ht : Continuous t) (hx : Continuous x) (h : ∀ z, x z ≠ 0) :
    Continuous (fun z => grow r (t z) (x z)) := by
  exact (continuous_const.add
    (((continuous_const.sub (continuous_subtype_val.comp ht)).mul continuous_const).div
      hx.norm (fun z => norm_ne_zero_iff.mpr (h z)))).smul hx

theorem inside (hr : 0 ≤ r) : {(0 : Model)} ⊆ closedBall (0 : Model) r :=
  Set.singleton_subset_iff.mpr (mem_closedBall_self hr)

theorem beyond {x : Model} : x ∈ (closedBall (0 : Model) r)ᶜ ↔ r < ‖x‖ := by
  rw [Set.mem_compl_iff,mem_closedBall,dist_zero_right,not_le]

def out (hr : 0 ≤ r) : space ({(0 : Model)}ᶜ) ⟶ space (closedBall (0 : Model) r)ᶜ :=
  TopCat.ofHom ⟨fun x => ⟨grow r 0 x.val,beyond.mpr (by
    rw [grow_norm hr _ (show x.val ≠ 0 from x.property)]
    have h := norm_pos_iff.mpr (show x.val ≠ 0 from x.property)
    simpa only [show (0 : I).val = (0 : ℝ) from rfl,sub_zero,one_mul] using lt_add_of_pos_left r h)⟩,
    (grow_cont r continuous_const continuous_subtype_val (fun z => z.property)).subtype_mk _⟩

def shrink_out (hr : 0 ≤ r) :
    TopCat.Homotopy (incl (Set.compl_subset_compl.mpr (inside hr)) ≫ out hr)
      (𝟙 (space (closedBall (0 : Model) r)ᶜ)) where
  toContinuousMap :=
    ⟨fun p => ⟨grow r p.1 p.2.val,beyond.mpr (by
      have h := beyond.mp p.2.property
      rw [grow_norm hr _ (norm_pos_iff.mp (hr.trans_lt h))]
      exact h.trans_le (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr p.1.property.2) hr)))⟩,
      (grow_cont r continuous_fst (continuous_subtype_val.comp continuous_snd)
        (fun p => norm_pos_iff.mp (hr.trans_lt (beyond.mp p.2.property)))).subtype_mk _⟩
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (grow_one r x.val)

def shrink_point (hr : 0 ≤ r) :
    TopCat.Homotopy (out hr ≫ incl (Set.compl_subset_compl.mpr (inside hr)))
      (𝟙 (space ({(0 : Model)}ᶜ))) where
  toContinuousMap :=
    ⟨fun p => ⟨grow r p.1 p.2.val,show grow r p.1 p.2.val ≠ 0 from by
      have h : p.2.val ≠ 0 := p.2.property
      rw [← norm_pos_iff,grow_norm hr _ h]
      exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h)
        (mul_nonneg (sub_nonneg.mpr p.1.property.2) hr)⟩,
      (grow_cont r continuous_fst (continuous_subtype_val.comp continuous_snd)
        (fun p => p.2.property)).subtype_mk _⟩
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (grow_one r x.val)

theorem ball_bijective (hr : 0 ≤ r) (K : Type) [Field K] (n : ℕ) :
    Function.Bijective ((nested (X := ambient) (inside hr)).onRel K (n+2)) :=
  nested_bijective (X := ambient) (inside hr)
    (restrict_bijective _ (out hr) (shrink_out hr) (shrink_point hr) K (n+1))

end Four
end
end ConjectureE.GeometricCohomology.Lefschetz.Support
