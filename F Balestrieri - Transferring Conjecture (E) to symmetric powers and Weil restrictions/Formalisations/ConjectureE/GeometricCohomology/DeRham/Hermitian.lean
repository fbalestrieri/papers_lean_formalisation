import ConjectureE.GeometricCohomology.DeRham.Angular

/-! # The Hermitian product and horizontal projection -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

local notation "V" n:arg => Fin n → ℂ

namespace Projective
open scoped ComplexConjugate

def hermitian (z u : V n) : ℂ := ∑ i, conj (z i) * u i

def len (z : V n) : ℝ := (hermitian z z).re

theorem hermitian_symm (z u : V n) : hermitian u z = conj (hermitian z u) := by
  simp [hermitian,map_sum,mul_comm]

theorem hermitian_smul (c : ℂ) (z u : V n) :
    hermitian z (c • u) = c * hermitian z u := by
  simp [hermitian,Finset.mul_sum,mul_left_comm]

theorem hermitian_smul_left (c : ℂ) (z u : V n) :
    hermitian (c • z) u = conj c * hermitian z u := by
  simp [hermitian,Finset.mul_sum,mul_assoc]

theorem hermitian_add (z u v : V n) :
    hermitian z (u+v) = hermitian z u + hermitian z v := by
  simp [hermitian,mul_add,Finset.sum_add_distrib]

theorem hermitian_sub (z u v : V n) :
    hermitian z (u-v) = hermitian z u - hermitian z v := by
  simp [hermitian,mul_sub,Finset.sum_sub_distrib]

theorem hermitian_self (z : V n) : hermitian z z = len z := by
  apply Complex.ext
  · simp [len]
  · have h := congrArg Complex.im (hermitian_symm z z)
    simp only [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

theorem len_pos {z : V n} (hz : z ≠ 0) : 0 < len z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have he : len z = ∑ i, Complex.normSq (z i) := by
    simp [len,hermitian,Complex.re_sum,Complex.normSq_apply]
  rw [he]
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

def productL : (V n) →L[ℝ] (V n) →L[ℝ] ℂ :=
  ∑ i : Fin n, (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))
    (ContinuousLinearMap.proj i)

theorem productL_apply (z u : V n) : productL z u = hermitian z u := by
  simp only [productL,ContinuousLinearMap.sum_apply]
  rfl

theorem transverse_pos {z u : V n} (hz : z ≠ 0) (hu : ∀ c : ℂ, u ≠ c • z) :
    0 < len u - Complex.normSq (hermitian z u) / len z := by
  let c := hermitian z u / len z
  let h := u - c • z
  have hn : (len z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (len_pos hz).ne'
  have he : hermitian z h = 0 := by
    dsimp [h,c]
    rw [hermitian_sub,hermitian_smul,hermitian_self,div_mul_cancel₀ _ hn,sub_self]
  have hv : hermitian h h = hermitian u h := by
    have h' : hermitian h u = hermitian h h := by
      nth_rw 3 [show h = u - c • z from rfl]
      rw [hermitian_sub,hermitian_smul,hermitian_symm z h,he,map_zero,mul_zero,sub_zero]
    rw [hermitian_symm h u,h',← hermitian_symm h h]
  have hh : len h = len u - Complex.normSq (hermitian z u) / len z := by
    change (hermitian h h).re = _
    rw [hv,show h = u - c • z from rfl,hermitian_sub,hermitian_smul,hermitian_symm z u]
    simp [c,div_mul_eq_mul_div,Complex.mul_conj,len]
  rw [← hh]
  exact len_pos (sub_ne_zero.mpr (hu c))

end Projective
end DeRham

end
end ConjectureE.GeometricCohomology
