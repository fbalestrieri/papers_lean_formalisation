import ConjectureE.SheafLift.ProductBrauer
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # The Kummer direct sum for a finite product -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

open AuxiliaryProduct
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
theorem has_point (p : X ⟶ space k) [Smooth p] [GeometricallyIntegral p] :
    Nonempty (RationalPoint p) := by
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,hx⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := X))).nonempty
  exact ⟨(pointEquivClosedPoint p).symm ⟨x,hx⟩⟩

variable {m : ℕ}

def productSum (B : Fin m → Over (space k)) (n : ℕ)
    (a : ∀ i, H (B i).left n 2) : H (product B).left n 2 :=
  ∑ i, rootsPullback (AuxiliaryProduct.projection B i).left n 2 (a i)

omit [CharZero k] [IsAlgClosed k] in
theorem productSum_succ (B : Fin (m+1) → Over (space k))
    (a : ∀ i, H (B i).left n 2) :
    productSum B n a =
      rootsPullback (pullback.fst (B 0).hom (product (fun i : Fin m => B i.succ)).hom) n 2 (a 0) +
      rootsPullback (pullback.snd (B 0).hom (product (fun i : Fin m => B i.succ)).hom) n 2
        (productSum (fun i : Fin m => B i.succ) n (fun i => a i.succ)) := by
  unfold productSum
  rw [Fin.sum_univ_succ,map_sum]
  refine congrArg (_ + ·) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp]
  rfl

omit [CharZero k] in
theorem binary_injective {p : X ⟶ space k} {q : Y ⟶ space k}
    {i : T ⟶ X} {f : T ⟶ Y} (sq : IsPullback i f p q)
    (x : RationalPoint p) (y : RationalPoint q)
    {a b : H X n 2} {c d : H Y n 2}
    (h : rootsPullback i n 2 a + rootsPullback f n 2 c =
         rootsPullback i n 2 b + rootsPullback f n 2 d) : a = b ∧ c = d := by
  have h₀ := congrArg (rootsPullback (slice sq.flip y) n 2) h
  have h₁ := congrArg (rootsPullback (slice sq x) n 2) h
  simp only [map_add,cross_zero sq.flip,same sq.flip,add_zero] at h₀
  simp only [map_add,cross_zero sq,same sq,zero_add] at h₁
  exact ⟨h₀,h₁⟩

end
end ConjectureE.SheafLift.RootTrace
