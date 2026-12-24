import ConjectureE.LineDescent.UnitDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # The invertible ideal attached to a multiplicative descent datum -/

open scoped TensorProduct nonZeroDivisors
open Algebra.TensorProduct
namespace ConjectureE.LineDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain A] [Module.FaithfullyFlat A B]

abbrev content (A : Type) [CommRing A] [Algebra A B] (b : B) : Ideal A :=
  Ideal.comap (algebraMap A B) (Ideal.span {b})

omit [IsDomain A] in
theorem content_map {b : B} (d : B ⊗[A] B) (e : right A B b = left A B b * d) :
    Ideal.map (algebraMap A B) (content A b) = Ideal.span {b} :=
  le_antisymm Ideal.map_comap_le
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (solution_ideal d e)))

theorem inverse_solution {b c : B} {a : A} (ha : a ≠ 0) (h : algebraMap A B a = b * c)
    (d : (B ⊗[A] B)ˣ) (hb : right A B b = left A B b * d.val) :
    right A B c = left A B c * (d⁻¹).val := by
  have hr : IsLeftRegular (right A B b) := by
    apply IsLeftRegular.of_mul (a := right A B c)
    rw [← map_mul,mul_comm,← h,AlgHom.commutes]
    exact fun _ _ e => smul_right_injective (B ⊗[A] B) ha
      (by dsimp only; rw [Algebra.smul_def,Algebra.smul_def]; exact e)
  apply hr
  change right A B b * right A B c = right A B b * _
  rw [← map_mul,← h,AlgHom.commutes,hb,mul_mul_mul_comm,show d.val * (d⁻¹).val = 1 from d.val_inv,mul_one,
    ← map_mul,← h,AlgHom.commutes]

theorem invertible_solution (d : (B ⊗[A] B)ˣ) (hd : Equation d.val) :
    ∃ (b : B) (a : A) (J : Ideal A), a ≠ 0 ∧ content A b * J = Ideal.span {a} ∧
      right A B b = left A B b * d.val := by
  haveI : Nontrivial B := (FaithfulSMul.algebraMap_injective A B).nontrivial
  obtain ⟨b,a,ha,⟨c,hc⟩,hb⟩ := generic_solution d.val hd d.ne_zero
  refine ⟨b,a,content A c,ha,?_,hb⟩
  apply Ideal.map_injective_of_faithfullyFlat (B := B)
  rw [Ideal.map_mul,content_map _ hb,content_map _ (inverse_solution ha hc d hb),
    Ideal.span_singleton_mul_span_singleton,← hc,Ideal.map_span,Set.image_singleton]

theorem scale_solution {d : B ⊗[A] B} {b : B} (hb : right A B b = left A B b * d)
    {r s : A} (hr : r ≠ 0) (hm : r ∈ content A b)
    (hs : ∀ a ∈ content A b, s*a ∈ Ideal.span {r}) :
    ∃ c : B, c ∣ algebraMap A B s ∧ right A B c = left A B c * d := by
  have he : algebraMap A B s * b ∈ Ideal.span {algebraMap A B r} := by
    have le : Ideal.span {s} * content A b ≤ Ideal.span {r} := Ideal.mul_le.mpr (by
      intro x hx a ha
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [mul_assoc]
      exact hs _ (Ideal.mul_mem_left _ _ ha))
    have hj := Ideal.map_mono (f := algebraMap A B) le
    rw [Ideal.map_mul,content_map _ hb,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton,Ideal.map_span,Set.image_singleton] at hj
    exact hj (Ideal.subset_span (by simp))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp he
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (show algebraMap A B r ∈ Ideal.span {b} from hm)
  refine ⟨c,⟨t,?_⟩,?_⟩
  · apply smul_right_injective B hr
    dsimp only
    rw [Algebra.smul_def,Algebra.smul_def,← mul_assoc,← hc,mul_assoc,← ht,mul_comm]
  apply smul_right_injective (B ⊗[A] B) hr
  dsimp only
  rw [← smul_mul_assoc,← map_smul,← map_smul,Algebra.smul_def,← hc,map_mul,map_mul,
    AlgHom.commutes,AlgHom.commutes,hb,mul_assoc]

end
end ConjectureE.LineDescent
