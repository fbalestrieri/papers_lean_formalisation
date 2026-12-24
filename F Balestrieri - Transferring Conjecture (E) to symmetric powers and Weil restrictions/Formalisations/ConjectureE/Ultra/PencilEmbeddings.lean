import ConjectureE.Ultra.PencilFields

/-! # Two embeddings of the generic section with compatible parameters -/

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

theorem line_embedding {g : L →+* E} {s : E}
    (h : Function.Injective (eval₂RingHom g s)) :
    ∃ i : Line L →+* E, (∀ a, i (coeff L a) = g a) ∧ i (slope L) = s := by
  refine ⟨IsFractionRing.lift h,fun a => ?_,?_⟩
  · rw [coeff_apply]
    exact (IsFractionRing.lift_algebraMap h _).trans (eval₂_C ..)
  exact (IsFractionRing.lift_algebraMap h _).trans (eval₂_X ..)

variable {x y : L} (h : Function.Injective (atPair F x y))

theorem same_parameters {i j : Line L →+* E}
    (hc : ∀ a : F, i (coeff L (algebraMap F L a)) = j (coeff L (algebraMap F L a)))
    (hs : i (slope L) = j (slope L))
    (ht : i (slope L) * i (coeff L y) + i (coeff L x) =
      j (slope L) * j (coeff L y) + j (coeff L x)) :
    i.comp (inclusion h) = j.comp (inclusion h) := by
  apply IsLocalization.ringHom_ext F[X][X]⁰
  refine Polynomial.ringHom_ext (fun p => ?_) ?_
  · let f := (i.comp (inclusion h)).comp (parameter F)
    let g := (j.comp (inclusion h)).comp (parameter F)
    refine DFunLike.congr_fun (show f.comp C = g.comp C from
      Polynomial.ringHom_ext (fun a => ?_) ?_) p
    · change i (inclusion h (parameter F (C (C a)))) = j (inclusion h (parameter F (C (C a))))
      rw [inclusion_apply,parameters_C,Polynomial.map_C,← coeff_apply]
      exact hc a
    change i (inclusion h (parameter F (C X))) = j (inclusion h (parameter F (C X)))
    rw [inclusion_slope]
    exact hs
  change i (inclusion h (parameter F X)) = j (inclusion h (parameter F X))
  rw [inclusion_intercept,map_add,map_add,map_mul,map_mul]
  exact ht

theorem embeddings [Infinite L] (f : L ⊗[F] L →+* E) (hf : Function.Injective f) :
    ∃ i j : Line L →+* E, (∀ a, i (coeff L a) = f (l F L a)) ∧
      (∀ a, j (coeff L a) = f (r F L a)) ∧ i.comp (inclusion h) = j.comp (inclusion h) := by
  let s := (f (l F L x) - f (r F L x)) / (f (r F L y) - f (l F L y))
  let σ := Algebra.TensorProduct.comm F L L
  obtain ⟨hne,hl⟩ := generic_slope h f hf
  have hr := (generic_slope h (f.comp σ.toRingHom) (hf.comp σ.injective)).2
  have sl (a) : (f.comp σ.toRingHom) (l F L a) = f (r F L a) :=
    congrArg f (Algebra.TensorProduct.comm_tmul F a (1:L))
  have sr (a) : (f.comp σ.toRingHom) (r F L a) = f (l F L a) :=
    congrArg f (Algebra.TensorProduct.comm_tmul F (1:L) a)
  have he : (f.comp σ.toRingHom).comp (l F L).toRingHom = f.comp (r F L).toRingHom :=
    RingHom.ext sl
  have es : (f (r F L x) - f (l F L x)) / (f (l F L y) - f (r F L y)) = s := by
    rw [← neg_sub,← neg_sub (f (r F L y)),neg_div_neg_eq]
  rw [he,sl,sl,sr,sr,es] at hr
  obtain ⟨i,hi,hsi⟩ := line_embedding hl
  obtain ⟨j,hj,hsj⟩ := line_embedding hr
  refine ⟨i,j,hi,hj,same_parameters h (fun a => ?_) (hsi.trans hsj.symm) ?_⟩
  · rw [hi,hj]
    change f (l F L _) = f (r F L _)
    rw [AlgHom.commutes,AlgHom.commutes]
  rw [hsi,hsj,hi,hi,hj,hj]
  have hs : s * (f (r F L y) - f (l F L y)) = f (l F L x) - f (r F L x) :=
    div_mul_cancel₀ _ hne
  change s * f (l F L y) + f (l F L x) = s * f (r F L y) + f (r F L x)
  linear_combination -hs

end Pencil
end
end ConjectureE.Ultra
