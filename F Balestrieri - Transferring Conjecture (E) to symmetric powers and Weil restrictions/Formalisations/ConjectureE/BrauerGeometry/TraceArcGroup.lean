import ConjectureE.BrauerGeometry.TraceTraits

/-! # The common fixed field of the two arc involutions -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

variable [Algebra k E] {τ υ : Gal(E/k)}

theorem small_group {G : Type} [Group G] {s t : G} (hs : s * s = 1) (ht : t * t = 1)
    (hc : Commute s t) : (Subgroup.closure ({s,t} : Set G) : Set G).Finite := by
  let A : Set G := {1,s,t,s*t}
  have step (x : G) (hx : x ∈ ({s,t} : Set G)) (y : G) (hy : y ∈ A) :
      x * y ∈ A := by
    rcases hx with rfl | (rfl : x = t)
    · rcases hy with rfl | rfl | rfl | (rfl : y = x*t)
      · simp [A]
      · simp [A,hs]
      · simp [A]
      rw [← mul_assoc,hs,one_mul];simp [A]
    · rcases hy with rfl | rfl | rfl | (rfl : y = s*x)
      · simp [A]
      · simp [A,hc.symm.eq]
      · simp [A,ht]
      rw [← mul_assoc,← hc.eq,mul_assoc,ht,mul_one];simp [A]
  have sub : (Subgroup.closure ({s,t} : Set G) : Set G) ⊆ A := by
    intro g hg
    induction hg using Subgroup.closure_induction_left with
    | one => simp [A]
    | mul_left x hx y _ ih => exact step x hx y ih
    | inv_mul_cancel x hx y _ ih =>
      have he : x * x = 1 := by rcases hx with rfl | (rfl : x = t);exact hs;exact ht
      rw [inv_eq_of_mul_eq_one_right he]
      exact step x hx y ih
  exact (show A.Finite from by simp [A]).subset sub

theorem over_extension {R : Type} [CommRing R] [Algebra R E] [IsFractionRing R E]
    {a b : Gal(E/k)} (h : ∀ t : R, a (algebraMap R E t) = b (algebraMap R E t)) : a = b := by
  have he : a.toAlgHom.toRingHom = b.toAlgHom.toRingHom := IsFractionRing.ringHom_ext h
  exact AlgEquiv.ext (fun t => DFunLike.congr_fun he t)

namespace TwoStep
variable (D : TwoStep k)

theorem outer_involution : D.outer.τ * D.outer.τ = 1 := by
  apply over_extension (R := D.outer.R)
  intro x
  change D.outer.τ (D.outer.τ _) = algebraMap D.outer.R D.outer.E x
  rw [← D.outer.extends_to,← D.outer.extends_to,D.outer.square]

theorem inner_involution : D.υ * D.υ = 1 := by
  apply over_extension (R := D.outer.R)
  intro x
  change D.υ (D.υ _) = algebraMap D.outer.R D.outer.E x
  rw [← D.extends_to,← D.extends_to,D.square]

theorem commute : Commute D.outer.τ D.υ := by
  apply over_extension (R := D.outer.R)
  intro x
  change D.outer.τ (D.υ _) = D.υ (D.outer.τ _)
  rw [← D.extends_to,← D.outer.extends_to,← D.outer.extends_to,← D.extends_to,D.comm]

end TwoStep

end
end ConjectureE.BrauerGeometry.Trace
