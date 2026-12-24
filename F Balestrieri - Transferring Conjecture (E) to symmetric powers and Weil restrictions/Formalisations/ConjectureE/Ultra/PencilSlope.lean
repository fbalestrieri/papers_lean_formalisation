import ConjectureE.Ultra.GenericQuotient
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Coordinates of a generic affine pencil -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def atPair (F : Type) [Field F] [Algebra F L] (x y : L) : F[X][X] →ₐ[F] L :=
  ⟨eval₂RingHom (aeval y : F[X] →ₐ[F] L).toRingHom x, fun a => by
    change eval₂ _ x (C (C a)) = algebraMap F L a
    rw [eval₂_C]
    exact aeval_C y a⟩

theorem atPair_C (x y : L) (p : F[X]) : atPair F x y (C p) = aeval y p := eval₂_C ..
theorem atPair_X (F : Type) [Field F] [Algebra F L] (x y : L) : atPair F x y X = x := eval₂_X ..

abbrev l (F L : Type) [Field F] [Field L] [Algebra F L] : L →ₐ[F] L ⊗[F] L :=
  Algebra.TensorProduct.includeLeft

abbrev r (F L : Type) [Field F] [Field L] [Algebra F L] : L →ₐ[F] L ⊗[F] L :=
  Algebra.TensorProduct.includeRight

theorem generic_slope [Infinite L] {x y : L} (h : Function.Injective (atPair F x y))
    {E : Type} [Field E] (f : L ⊗[F] L →+* E) (hf : Function.Injective f) :
    f (r F L y) - f (l F L y) ≠ 0 ∧ Function.Injective
      (eval₂RingHom (f.comp (l F L).toRingHom)
        ((f (l F L x) - f (r F L x)) / (f (r F L y) - f (l F L y)))) := by
  let A := L ⊗[F] F[X][X]
  let i : L →ₐ[F] A := Algebra.TensorProduct.includeLeft
  let j : F[X][X] →ₐ[F] A := Algebra.TensorProduct.includeRight
  let u := Algebra.TensorProduct.map (AlgHom.id F L) (atPair F x y)
  have hu : Function.Injective u :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id : L →ₗ[F] L) (atPair F x y).toLinearMap
      Function.injective_id h
  have hi (a) : u (i a) = l F L a := by
    change u (a ⊗ₜ[F] (1:F[X][X])) = _
    rw [show u = _ from rfl,Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have hj (a) : u (j a) = r F L (atPair F x y a) := by
    change u ((1:L) ⊗ₜ[F] a) = _
    rw [show u = _ from rfl,Algebra.TensorProduct.map_tmul,map_one]
    rfl
  let a := j (C X) - i y
  let b := i x - j X
  have hs (t : L) : ∃ g : A →+* L, g.comp i.toRingHom = RingHom.id _ ∧ g a = 1 ∧ g b = t := by
    let ψ := Algebra.TensorProduct.lift (AlgHom.id F L) (atPair F (x-t) (y+1))
      (fun _ _ => Commute.all ..)
    have h₁ (z) : ψ (i z) = z := by
      change ψ (z ⊗ₜ[F] (1:F[X][X])) = _
      rw [show ψ = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
      rfl
    have h₂ (z) : ψ (j z) = atPair F (x-t) (y+1) z := by
      change ψ ((1:L) ⊗ₜ[F] z) = _
      rw [show ψ = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    refine ⟨ψ.toRingHom,RingHom.ext h₁,?_,?_⟩
    · change ψ (j (C X) - i y) = _
      rw [map_sub,h₂,h₁,atPair_C,aeval_X,add_sub_cancel_left]
    · change ψ (i x - j X) = _
      rw [map_sub,h₁,h₂,atPair_X,sub_sub_cancel]
  have H := quotient_generic i.toRingHom (f.comp u.toRingHom) (hf.comp hu) a b hs
  have he : (f.comp u.toRingHom).comp i.toRingHom = f.comp (l F L).toRingHom :=
    RingHom.ext fun z => congrArg f (hi z)
  have ha : (f.comp u.toRingHom) a = f (r F L y) - f (l F L y) := by
    change f (u (j (C X) - i y)) = _
    rw [map_sub,map_sub,hj,hi,atPair_C,aeval_X]
  have hb : (f.comp u.toRingHom) b = f (l F L x) - f (r F L x) := by
    change f (u (i x - j X)) = _
    rw [map_sub,map_sub,hj,hi,atPair_X]
  rwa [he,ha,hb] at H

end Pencil
end
end ConjectureE.Ultra
