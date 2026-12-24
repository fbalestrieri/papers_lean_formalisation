import ConjectureE.Weil.GenerationByTrace

/-! # Transport of the geometric Kummer decomposition -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable {I J : Type} [Fintype I] [Fintype J] {T U : Scheme.{0}} {n : ℕ}

def pullSum {A : I → Scheme.{0}} (f : ∀ i, T ⟶ A i) (n : ℕ)
    (x : ∀ i, H (A i) n 2) : H T n 2 :=
  ∑ i, rootsPullback (f i) n 2 (x i)

theorem pullSum_compare {A : I → Scheme.{0}} {B : J → Scheme.{0}}
    (f : ∀ i, T ⟶ A i) (g : ∀ j, U ⟶ B j) (e : I ≃ J) (t : T ⟶ U) [IsIso t]
    (l : ∀ i, A i ⟶ B (e i)) [∀ i, IsIso (l i)] (w : ∀ i, f i ≫ l i = t ≫ g (e i))
    (h : Function.Bijective (pullSum g n)) : Function.Bijective (pullSum f n) := by
  let a := (Equiv.piCongrLeft (fun j => H (B j) n 2) e).symm
  let b := Equiv.piCongrRight (fun i =>
    Equiv.ofBijective (rootsPullback (l i) n 2) (roots_bijective (l i) n 2))
  apply (Function.Bijective.of_comp_iff _ (a.trans b).bijective).mp
  convert (roots_bijective t n 2).comp h using 1
  funext x
  rw [Function.comp_apply,Function.comp_apply,pullSum,pullSum,map_sum]
  apply Fintype.sum_equiv e
  intro i
  change rootsPullback (f i) n 2 (rootsPullback (l i) n 2 (x (e i))) = _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,w,rootsPullback_comp,AddMonoidHom.comp_apply]

end
end ConjectureE.Weil
