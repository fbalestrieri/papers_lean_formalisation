import ConjectureE.GeometricCohomology.Jets.Characters
import ConjectureE.GeometricCohomology.Jets.Holomorphic

/-! # Holomorphic branches of simple polynomial roots -/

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

open Polynomial

variable {m : ℕ}

theorem holomorphic_eval (P : MvPolynomial (Fin m) ℂ) (u : Fin m → ℂ) :
    AnalyticAt ℂ (fun x => MvPolynomial.eval x P) u := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt u)

abbrev evaluate (P : Polynomial (MvPolynomial (Fin m) ℂ))
    (x : (Fin m → ℂ) × ℂ) : ℂ := eval₂ (MvPolynomial.eval x.1) x.2 P

theorem holomorphic_polynomial (P : Polynomial (MvPolynomial (Fin m) ℂ))
    (u : (Fin m → ℂ) × ℂ) : AnalyticAt ℂ (evaluate P) u := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold evaluate at *
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    unfold evaluate
    simp only [eval₂_monomial]
    exact ((holomorphic_eval a _).comp analyticAt_fst).mul (analyticAt_snd.pow n)

theorem unique_root (P Q : Polynomial (MvPolynomial (Fin m) ℂ)) (u : Fin m → ℂ) (b : ℂ)
    (hp : evaluate P (u,b) = 0) (hd : evaluate P.derivative (u,b) ≠ 0)
    (hq : evaluate Q (u,b) ≠ 0) :
    ∃ g : (Fin m → ℂ) → ℂ, AnalyticAt ℂ g u ∧ g u = b ∧
      (∀ᶠ v in 𝓝 u, evaluate P (v,g v) = 0 ∧ evaluate Q (v,g v) ≠ 0) ∧
      ∀ᶠ z in 𝓝 (u,b), evaluate P z = 0 → z.2 = g z.1 := by
  have ha := holomorphic_polynomial P (u,b)
  have hL := ha.differentiableAt.hasFDerivAt
  have hL' := hL.comp b (hasFDerivAt_prodMk_right u b)
  have h := ((P.map (MvPolynomial.eval u)).hasStrictDerivAt b).hasDerivAt.hasFDerivAt
  simp only [derivative_map,Polynomial.eval_map] at h
  have e := hL'.unique h
  have hinj (v : ℂ) (hv : fderiv ℂ (evaluate P) (u,b) (0,v) = 0) : v = 0 := by
    have H := congrArg (fun a : ℂ →L[ℂ] ℂ => a v) e
    change fderiv ℂ (evaluate P) (u,b) (0,v) = v * evaluate P.derivative (u,b) at H
    exact (mul_eq_zero.mp (H.symm.trans hv)).resolve_right hd
  obtain ⟨g,hg,hb,hp',he⟩ := Morse.implicit_section ha hL hinj rfl
  have ht : Tendsto (fun v => (v,g v)) (𝓝 u) (𝓝 (u,b)) := by
    rw [← hb]
    exact tendsto_id.prodMk_nhds hg.continuousAt.tendsto
  rw [hp] at hp' he
  exact ⟨g,hg,hb,hp'.and (((holomorphic_polynomial Q _).continuousAt.tendsto.comp ht).eventually_ne hq),he⟩

theorem chart_of_inverse {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} {g : F → E} {x : E} (hg : Continuous g)
    (hf : ∀ᶠ u in 𝓝 x, ContinuousAt f u ∧ g (f u) = u)
    (h : ∀ᶠ v in 𝓝 (f x), f (g v) = v) :
    ∃ C : OpenPartialHomeomorph E F, (⇑C : E → F) = f ∧ (⇑C.symm : F → E) = g ∧
      x ∈ C.source := by
  obtain ⟨U,hU,oU,iU⟩ := mem_nhds_iff.mp hf
  obtain ⟨V,hV,oV,iV⟩ := mem_nhds_iff.mp h
  let C : OpenPartialHomeomorph E F := {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun u hu => ⟨hu.2,show g (f u) ∈ U by rw [(hU hu.1).2]; exact hu.1⟩
    map_target' := fun v hv => ⟨hv.2,show f (g v) ∈ V by rw [show f (g v) = v from hV hv.1]; exact hv.1⟩
    left_inv' := fun u hu => (hU hu.1).2
    right_inv' := fun v hv => hV hv.1
    open_source := isOpen_iff_mem_nhds.mpr fun u hu =>
      inter_mem (oU.mem_nhds hu.1) ((hU hu.1).1 (oV.mem_nhds hu.2))
    open_target := oV.inter (oU.preimage hg)
    continuousOn_toFun := fun u hu => (hU hu.1).1.continuousWithinAt
    continuousOn_invFun := hg.continuousOn }
  exact ⟨C,rfl,rfl,iU,iV⟩

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
