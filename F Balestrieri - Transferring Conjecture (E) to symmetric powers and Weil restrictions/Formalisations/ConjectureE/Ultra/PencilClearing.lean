import ConjectureE.Ultra.PencilDenominators

/-! # Clearing the denominator of a pencil parameter -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {E : Type} [Field E]

theorem join {S : Type} [CommRing S] (i j : L →+* S)
    (e : i.comp (algebraMap F L) = j.comp (algebraMap F L)) :
    ∃ f : L ⊗[F] L →+* S, (∀ a, f (l F L a) = i a) ∧ (∀ a, f (r F L a) = j a) := by
  letI : Algebra F S := (i.comp (algebraMap F L)).toAlgebra
  let u : L →ₐ[F] S := ⟨i,fun _ => rfl⟩
  let v : L →ₐ[F] S := ⟨j,fun a => DFunLike.congr_fun e.symm a⟩
  let f := Algebra.TensorProduct.lift u v (fun _ _ => Commute.all ..)
  refine ⟨f.toRingHom,fun a => ?_,fun a => ?_⟩
  · change f (a ⊗ₜ[F] (1:L)) = _
    rw [show f = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  change f ((1:L) ⊗ₜ[F] a) = _
  rw [show f = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

theorem join_ext {S : Type} [CommRing S] (f g : L ⊗[F] L →+* S)
    (hl : ∀ a, f (l F L a) = g (l F L a)) (hr : ∀ a, f (r F L a) = g (r F L a)) :
    f = g := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw]
  | tmul a b =>
    have he : a ⊗ₜ[F] b = l F L a * r F L b := by
      rw [l,r,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he,map_mul,map_mul,hl,hr]

variable {x y : L} {h : Function.Injective (atPair F x y)} [Algebra (Params F) (Line L)]
    (e : algebraMap (Params F) (Line L) = inclusion h)

include e in
theorem agree (a : Params F) :
    l (Params F) (Line L) (inclusion h a) = r (Params F) (Line L) (inclusion h a) := by
  rw [← e,AlgHom.commutes,AlgHom.commutes]

include e in
theorem clear_square (D : Subring (Line L ⊗[Params F] Line L))
    (hl : ∀ a, l (Params F) (Line L) (coeff L a) ∈ D)
    (hr : ∀ a, r (Params F) (Line L) (coeff L a) ∈ D)
    (z : Line L ⊗[Params F] Line L) : Clear D z := by
  let i := l (Params F) (Line L)
  let j := r (Params F) (Line L)
  have he : i (slope L) = j (slope L) := by
    rw [← inclusion_slope h]
    exact agree e _
  have ht := agree e (parameter F X)
  rw [inclusion_intercept,map_add,map_add,map_mul,map_mul] at ht
  change i (slope L) * i (coeff L y) + i (coeff L x) =
    j (slope L) * j (coeff L y) + j (coeff L x) at ht
  rw [← he] at ht
  have hc : Clear D (i (slope L)) := by
    refine ⟨i (coeff L y) - j (coeff L y),D.sub_mem (hl y) (hr y),?_,?_⟩
    · apply isRegular_iff_mem_nonZeroDivisors.mpr
      exact mem_nonZeroDivisors_iff_left.mpr fun _ hz => difference_regular (second_coordinate h e) hz
    · rw [show (i (coeff L y) - j (coeff L y)) * i (slope L) =
        j (coeff L x) - i (coeff L x) by linear_combination ht]
      exact D.sub_mem (hr x) (hl x)
  induction z using TensorProduct.induction_on with
  | zero => exact Clear.mem D.zero_mem
  | add z w hz hw => exact hz.add hw
  | tmul a b =>
    have hz : a ⊗ₜ[Params F] b = i a * j b := by
      change _ = (a ⊗ₜ[Params F] (1:Line L)) * ((1:Line L) ⊗ₜ[Params F] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [hz]
    exact (Clear.line i.toRingHom hl hc a).mul
      (Clear.line j.toRingHom hr (he ▸ hc : Clear D (j (slope L))) b)

end Pencil
end
end ConjectureE.Ultra
