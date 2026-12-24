import ConjectureE.SheafLift.FiniteRepresentative

/-! # The geometric restriction kernel in Kummer cohomology -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {n : ℕ}

abbrev FirstZero (p : X ⟶ space k) (n : ℕ) :=
  Subsingleton (Sheaf.H.{0} (rootsOfUnity (geometricSpace p) n) 1)

theorem point_first (k : Type) [Field k] (n : ℕ) : FirstZero (𝟙 (space k)) n := by
  let f := geometricStructure (𝟙 (space k))
  haveI : IsIso f := inferInstanceAs (IsIso (pullback.snd (𝟙 _) (fieldExtensionMap (AlgebraicClosure k))))
  have H := Brauer.higher_cohomology_zero (AlgebraicClosure k) (rootsOfUnity _ n) 0
  have he : (rootsPullback f n 1).comp (rootsPullback (inv f) n 1) = AddMonoidHom.id _ := by
    rw [← rootsPullback_comp,IsIso.hom_inv_id,rootsPullback_id]
  refine ⟨fun x y => ?_⟩
  have h := congrArg (rootsPullback f n 1) (H.elim (rootsPullback (inv f) n 1 x)
    (rootsPullback (inv f) n 1 y))
  rw [← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,he] at h
  exact h

/-- When geometric H¹ vanishes, every class in the kernel of geometric
restriction comes from the ground field, including for fields with real places. -/
theorem geometric_kernel [CharZero k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hn : 0 < n) (hx : FirstZero p n) :
    (geomRestriction p n).ker ≤ (rootsPullback p n 2).range := by
  intro v hv
  let f := 𝟙 (space k)
  have e : p ≫ f = p := Category.comp_id _
  haveI : GeometricallyIntegral f := geometric_integral_id _
  haveI : Smooth (p ≫ f) := by rw [e]; infer_instance
  haveI : GeometricallyIntegral (p ≫ f) := by rw [e]; infer_instance
  haveI : IsProper (p ≫ f) := by rw [e]; infer_instance
  have hy : FirstZero (p ≫ f) n := by rw [e]; exact hx
  refine geometric_descent (p := f) p hn (point_first k n) hy v 0 ?_
  rw [AddSubgroup.coe_zero,map_zero,e]
  exact (AddMonoidHom.mem_ker.mp hv).symm

end
end ConjectureE.SheafLift
