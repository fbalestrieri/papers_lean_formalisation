import ConjectureE.Ultra.SquareFiniteExtension

/-! # Regularity of the difference of two transcendental coordinates -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem equal_on_annihilator {T : Type} [CommRing T] [Algebra K T] (f g : L →ₐ[K] T)
    {z : T} {a : L} (h : f a * z = g a * z) (p : K[X]) :
    f (aeval a p) * z = g (aeval a p) * z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,add_mul,add_mul,hp,hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,aeval_C,AlgHom.commutes,
      AlgHom.commutes,map_pow,map_pow,map_pow,aeval_X,mul_assoc,mul_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,mul_assoc,h,← mul_assoc,mul_comm _ (g a),mul_assoc,ih]
      ring

/-- If the two copies of a coordinate agree on a nonzero tensor, all
its polynomial multiples lie in a fixed finite dimensional space. -/
theorem difference_regular {y : L} (hy : Transcendental K y) {z : L ⊗[K] L}
    (h : (y ⊗ₜ[K] (1:L) - (1:L) ⊗ₜ[K] y) * z = 0) : z = 0 := by
  classical
  by_contra hn
  rw [sub_mul,sub_eq_zero] at h
  let f : L →ₐ[K] L ⊗[K] L := Algebra.TensorProduct.includeLeft
  let g : L →ₐ[K] L ⊗[K] L := Algebra.TensorProduct.includeRight
  have he := equal_on_annihilator f g (a := y) h
  let b := Module.Free.chooseBasis K L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := L) b
  have H : ∃ i, e z i ≠ 0 := by
    by_contra! h
    exact hn (e.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i,hi⟩ := H
  have right (v : L ⊗[K] L) (a : L) : e (g a * v) i = a * e v i := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add,map_add,Finsupp.add_apply,hx,hy]
    | tmul x c =>
      change e (((1:L) ⊗ₜ[K] a) * (x ⊗ₜ[K] c)) i = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
      simp only [e,TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,Algebra.smul_def]
      ring
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset z
  let W := Submodule.span K (Prod.snd '' (↑s : Set (L × L)))
  haveI : Module.Finite K W := Module.Finite.span_of_finite K (s.finite_toSet.image _)
  let d := (LinearMap.mulRight K (e z i)).comp (aeval y : K[X] →ₐ[K] L).toLinearMap
  have into (p : K[X]) : d p ∈ W := by
    change aeval y p * e z i ∈ W
    rw [← right,← he,hs,Finset.mul_sum,map_sum,Finsupp.finsetSum_apply]
    apply Submodule.sum_mem
    intro t ht
    change e ((aeval y p ⊗ₜ[K] (1:L)) * _) i ∈ W
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    change TensorProduct.equivFinsuppOfBasisLeft b _ i ∈ W
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    exact W.smul_mem _ (Submodule.subset_span ⟨t,ht,rfl⟩)
  apply Polynomial.not_finite (R := K)
  apply Module.Finite.of_injective (d.codRestrict W into)
  intro p q hpq
  exact transcendental_iff_injective.mp hy (mul_right_cancel₀ hi (congrArg Subtype.val hpq))

end
end ConjectureE.Ultra
