import ConjectureE.SymmetricModels.DiscSquares
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Separating the branches of a formal arc by reparametrisation -/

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

variable {ι : Type} [DecidableEq ι]

def double (c : F) : F⟦X⟧ →+* F⟦X⟧ :=
  (expand 2 (by decide : 2 ≠ 0)).toRingHom.comp (rescale c)

theorem coeff_double (c : F) (a : F⟦X⟧) (n : ℕ) :
    coeff n (double c a) = if 2 ∣ n then c ^ (n / 2) * coeff (n / 2) a else 0 := by
  change coeff n (expand 2 (by decide) (rescale c a)) = _
  rw [coeff_expand,coeff_rescale]

theorem sign_double (c : F) (a : F⟦X⟧) : rescale (-1) (double c a) = double c a := by
  ext n
  rw [coeff_rescale,coeff_double]
  split
  next h => rw [(even_iff_two_dvd.mpr h).neg_one_pow,one_mul]
  rw [mul_zero]

theorem map_double (τ : F →+* F) (c : F) (a : F⟦X⟧) :
    PowerSeries.map τ (double c a) = double (τ c) (PowerSeries.map τ a) := by
  ext n
  rw [coeff_map,coeff_double,coeff_double,coeff_map]
  split <;> simp

theorem map_sign (τ : F →+* F) (a : F⟦X⟧) :
    PowerSeries.map τ (rescale (-1) a) = rescale (-1) (PowerSeries.map τ a) := by
  ext n
  rw [coeff_rescale,coeff_map,coeff_map,coeff_rescale,map_mul,map_pow,map_neg,map_one]

def branch (i j : ι) (w : ι → F) (l : ι) : F⟦X⟧ →+* F⟦X⟧ :=
  if l = i then RingHom.id _ else if l = j then rescale (-1) else double (w l)

theorem branch_constant (i j : ι) (w : ι → F) (l : ι) (c : F) :
    branch i j w l (C c) = C c := by
  unfold branch
  split_ifs
  · rfl
  · exact scale_constant _ _
  change expand 2 (by decide) (rescale (w l) (C c)) = _
  rw [scale_constant,expand_C]

theorem branch_origin (i j : ι) (w : ι → F) (l : ι) (a : F⟦X⟧) :
    constantCoeff (branch i j w l a) = constantCoeff a := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  unfold branch
  split_ifs
  · exact coeff_zero_eq_constantCoeff_apply a
  · rw [coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply]
  rw [coeff_double]; simp

theorem branch_sign {i j : ι} (hij : i ≠ j) (w : ι → F) (l : ι) (a : F⟦X⟧) :
    rescale (-1) (branch i j w l a) = branch i j w (Equiv.swap i j l) a := by
  by_cases h : l = i
  · subst l; simp [branch,hij.symm]
  by_cases e : l = j
  · subst l; simp [branch,hij.symm,scale_involution]
  rw [Equiv.swap_apply_of_ne_of_ne h e]
  simp [branch,h,e,sign_double]

theorem branch_change {i j : ι} {w : ι → F} {β : Equiv.Perm ι} (hi : β i = i)
    (hj : β j = j) (τ : F →+* F) (hw : ∀ l, τ (w l) = w (β l))
    (l : ι) (a : F⟦X⟧) (ha : PowerSeries.map τ a = a) :
    PowerSeries.map τ (branch i j w l a) = branch i j w (β l) a := by
  have bi : β l = i ↔ l = i := by rw [← hi,EmbeddingLike.apply_eq_iff_eq]; rw [hi]
  have bj : β l = j ↔ l = j := by rw [← hj,EmbeddingLike.apply_eq_iff_eq]; rw [hj]
  simp only [branch,bi,bj]
  split_ifs
  · exact ha
  · rw [map_sign,ha]
  rw [map_double,ha,hw]

theorem branch_distinct [CharZero F] (i j : ι) {w : ι → F} (hw : Function.Injective w)
    (a : F⟦X⟧) (ha : coeff 1 a = 1) : Function.Injective (fun l => branch i j w l a) := by
  intro l m h
  have H := congrArg (coeff (R := F) 1) h
  have G := congrArg (coeff (R := F) 2) h
  dsimp only [branch] at H G
  have hn : (1 : F) ≠ -1 := by
    intro ht
    apply two_ne_zero (α := F)
    rw [one_add_one_eq_two.symm]
    exact add_eq_zero_iff_eq_neg.mpr ht
  split_ifs at H G <;> norm_num [coeff_double,coeff_rescale,ha] at H
  all_goals first | grind | exact hw (by simpa [coeff_double,ha] using G)

end Arcs
end
end ConjectureE.Symmetric
