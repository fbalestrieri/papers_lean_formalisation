import ConjectureE.GeometricCohomology.Jets.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

/-! # Analytic connectedness of local traces of algebraic open subsets -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace AuxiliaryProduct Monic.Parameters CategoryTheory.Limits
open SmoothDimension TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Star
variable {r n : ℕ} (l : Fin (r+1))

open Metric
open scoped unitInterval

theorem finite_exception (x y : Fin r → ℂ) (P : Polys r) (hx : MvPolynomial.eval x P ≠ 0) :
    {z : ℂ | MvPolynomial.eval (x + z • (y-x)) P = 0}.Finite := by
  let f : Polys r →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) +
      Polynomial.X * Polynomial.C (y i - x i))
  have he (z : ℂ) : (Polynomial.evalRingHom z).comp f =
      MvPolynomial.eval (x + z • (y-x)) := by
    ext i <;> simp [f]
  have hh (z : ℂ) : MvPolynomial.eval (x + z • (y-x)) P = (f P).eval z :=
    DFunLike.congr_fun (he z).symm P
  have hn : f P ≠ 0 := by
    intro h
    have H := hh 0
    rw [zero_smul,add_zero,h,Polynomial.eval_zero] at H
    exact hx H
  exact (Polynomial.finite_setOf_isRoot hn).subset (fun z hz => (hh z).symm.trans hz)

theorem joined_small {U : Set (Fin r → ℂ)} {x : Fin r → ℂ} (h : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, JoinedIn U x y := by
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact ((isPathConnected_ball hR).joinedIn _ (mem_ball_self hR) _ hy).mono hr

theorem shifted_segment (x y : Fin r → ℂ) (z : ℂ) (t : ℝ) :
    x + (↑t + z) • (y-x) =
      (x + z • (y-x)) + t • ((x + (1+z) • (y-x)) - (x + z • (y-x))) := by
  rw [add_smul,add_smul,one_smul,add_sub_add_left_eq_sub,add_sub_cancel_right,
    Complex.coe_smul,add_comm (t • _),add_assoc]

theorem connected_inter {A : Set (Fin r → ℂ)} (ho : IsOpen A) (hn : A.Nonempty)
    (h : ∀ x ∈ A, ∃ P : Polys r, MvPolynomial.eval x P ≠ 0 ∧
      ∀ y, MvPolynomial.eval y P ≠ 0 → y ∈ A) (a : Fin r → ℂ) {R : ℝ} (hR : 0 < R) :
    IsPathConnected (ball a R ∩ A) := by
  have hm : (ball a R ∩ A).Nonempty := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨P,hP,hU⟩ := h _ hz
    by_contra hx
    apply hP
    have H : P = 0 := by
      apply Connected.polynomial_identity (a := a)
      filter_upwards [ball_mem_nhds a hR] with y hy
      exact by_contra fun hp => hx ⟨y,hy,hU y hp⟩
    rw [H,map_zero]
  obtain ⟨x,hx⟩ := hm
  let U := ball a R ∩ A
  have hU : IsOpen U := isOpen_ball.inter ho
  refine ⟨x,hx,?_⟩
  intro y hy
  let f (z : ℂ) := x + z • (y-x)
  have f₀ : f 0 = x := by simp [f]
  have f₁ : f 1 = y := by simp [f]
  have h₀ : ∀ᶠ δ : ℝ in 𝓝 0, JoinedIn U x (f (δ * Complex.I)) := by
    have hc : Continuous (fun δ : ℝ => f (δ * Complex.I)) := by unfold f; fun_prop
    apply hc.continuousAt.eventually
    simpa only [Complex.ofReal_zero,zero_mul,f₀] using joined_small (hU.mem_nhds hx)
  have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, JoinedIn U y (f (1 + δ * Complex.I)) := by
    have hc : Continuous (fun δ : ℝ => f (1 + δ * Complex.I)) := by unfold f; fun_prop
    apply hc.continuousAt.eventually
    simpa only [Complex.ofReal_zero,zero_mul,add_zero,f₁] using joined_small (hU.mem_nhds hy)
  obtain ⟨P,hP,hA⟩ := h _ hx.2
  obtain ⟨δ,⟨hδ,hδ'⟩,hd⟩ := mem_closure_iff_nhds.mp
    (((finite_exception x y P hP).image Complex.im).countable.dense_compl ℝ 0) _
      (inter_mem h₀ h₁)
  refine hδ.trans (JoinedIn.trans ?_ hδ'.symm)
  refine ⟨⟨⟨fun t => f (t.val + δ * Complex.I),by unfold f; fun_prop⟩,
    by simp,by simp⟩,?_⟩
  intro t
  change f ((t.val : ℂ) + δ * Complex.I) ∈ ball a R ∩ A
  refine ⟨?_,hA _ (fun he => hd ⟨_,he,by simp⟩)⟩
  rw [show f ((t.val : ℂ) + δ * Complex.I) = _ from shifted_segment x y _ _]
  exact (convex_ball _ _).add_smul_sub_mem hδ.target_mem.1 hδ'.target_mem.1 t.property

end Star

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
