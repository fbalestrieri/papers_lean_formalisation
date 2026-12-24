import ConjectureE.LocalPoints.AuxiliaryFunction
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Lifting points of the integral plane model at almost all primes -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

open Filter

open Polynomial

namespace Plane
variable [Algebra ℤ[X] R] (b : PowerBasis ℤ[X] R)

def separant := aeval b.gen (derivative b.minpolyGen)

theorem separant_ne [Nontrivial R] : separant b ≠ 0 := by
  have hd : 0 < b.minpolyGen.natDegree := b.natDegree_minpolyGen.symm ▸ b.dim_pos
  have h : derivative b.minpolyGen ≠ 0 := by
    intro he
    have H := coeff_derivative b.minpolyGen (b.minpolyGen.natDegree-1)
    rw [he,coeff_zero,Nat.sub_add_cancel hd,b.minpolyGen_monic.coeff_natDegree,one_mul,
      ← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd] at H
    exact (Nat.cast_ne_zero.mpr hd.ne') H.symm
  intro hz
  have he := b.dim_le_natDegree_of_root h hz
  have hn := natDegree_derivative_lt hd.ne'
  rw [b.natDegree_minpolyGen] at hn
  exact hn.not_ge he

variable [Fact p.Prime]

theorem reduction_zero (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]

theorem lift_residue (a : ZMod p) : ∃ t : ℤ_[p], PadicInt.toZMod t = a := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  exact ⟨n,map_natCast _ _⟩

theorem lift_simple (f : R →+* ZMod p) (h : f (separant b) ≠ 0) :
    ∃ g : R →+* ℤ_[p], PadicInt.toZMod.comp g = f := by
  obtain ⟨a,ha⟩ := lift_residue (f (x R))
  obtain ⟨c,hc⟩ := lift_residue (f b.gen)
  let r : ℤ[X] →+* ℤ_[p] := (aeval a).toRingHom
  letI := r.toAlgebra
  have hr : PadicInt.toZMod.comp (algebraMap ℤ[X] ℤ_[p]) = f.comp (base R) := by
    refine Polynomial.ringHom_ext (fun z => ?_) ?_
    · rw [show (C z : ℤ[X]) = (z : ℤ[X]) from map_intCast C z,map_intCast,map_intCast]
    · change PadicInt.toZMod (aeval a X) = _
      rw [aeval_X,ha]; rfl
  have he (P : ℤ[X][X]) : PadicInt.toZMod (aeval c P) = f (aeval b.gen P) := by
    simp only [aeval_def,eval₂_eq_eval_map]
    rw [← eval₂_at_apply,← eval₂_at_apply,eval₂_eq_eval_map,eval₂_eq_eval_map,
      Polynomial.map_map,Polynomial.map_map,hr,hc]
  have hz : ‖aeval c b.minpolyGen‖ < 1 := (reduction_zero _).mp
    (by rw [he,b.aeval_minpolyGen,map_zero])
  have hd : ‖aeval c (derivative b.minpolyGen)‖ = 1 :=
    (PadicInt.norm_le_one _).antisymm (le_of_not_gt fun he' =>
      h ((he _).symm.trans ((reduction_zero _).mpr he')))
  obtain ⟨z,hz',near,_⟩ := hensels_lemma (F := b.minpolyGen) (a := c) (by rwa [hd,one_pow])
  rw [b.minpolyGen_eq] at hz'
  rw [hd,← reduction_zero,map_sub,sub_eq_zero,hc] at near
  let g := b.lift z hz'
  refine ⟨g.toRingHom,determines b _ _ _ ?_ ?_⟩
  · change PadicInt.toZMod (g (algebraMap ℤ[X] R X)) = _
    rw [g.commutes]
    exact DFunLike.congr_fun hr X
  · change PadicInt.toZMod (b.lift z hz' b.gen) = _
    rwa [b.lift_gen]

include b in
theorem points_padic [IsDomain R] {D : Derivation ℤ R R}
    (con : RationalConstants D) (dx : D (x R) ≠ 0) {w : R} (hw : w ≠ 0) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime], ∃ g : R →+* ℚ_[l], g w ≠ 0 := by
  filter_upwards [points_mod b D con dx (mul_ne_zero (separant_ne b) hw)] with l h hl
  obtain ⟨f,hf⟩ := h hl.out
  rw [map_mul] at hf
  obtain ⟨g,hg⟩ := lift_simple b f (left_ne_zero_of_mul hf)
  refine ⟨(algebraMap ℤ_[l] ℚ_[l]).comp g,?_⟩
  intro he
  have he' : g w = 0 := (IsFractionRing.injective ℤ_[l] ℚ_[l])
    (he.trans (map_zero _).symm)
  exact right_ne_zero_of_mul hf (by rw [← hg,RingHom.comp_apply,he',map_zero])

end Plane
end
end ConjectureE.LocalPoints
