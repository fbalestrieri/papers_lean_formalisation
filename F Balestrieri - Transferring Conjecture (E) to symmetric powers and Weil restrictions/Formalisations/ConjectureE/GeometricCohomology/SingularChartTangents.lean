import ConjectureE.GeometricCohomology.Restriction.AffineImmersion

/-! # Tangent injectivity on compatible affine charts -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open CategoryTheory.Limits Module
namespace Submanifold
open Lefschetz.Analytic

variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField} {m n : ℕ}
    [Algebra ℂ A] [Algebra ℂ B]
    {s : Fin n → A} {t : Fin m → B} {x : A →ₐ[ℂ] ℂ} {y : B →ₐ[ℂ] ℂ}

variable (C : CoordinateChart s x) (D : CoordinateChart t y) (f : A →ₐ[ℂ] B)

abbrev transition (s : Fin n → A) (D : CoordinateChart t y) (f : A →ₐ[ℂ] B)
    (u : Fin m → ℂ) : Fin n → ℂ :=
  coordinates s ((D.map u).comp f)

theorem transition_analytic :
    AnalyticAt ℂ (transition s D f) (coordinates t y) :=
  AnalyticAt.pi fun j => D.value (f (s j))

include C in
theorem transition_eq (h : y.comp f = x) :
    ∀ᶠ u in 𝓝 (coordinates t y), C.map (transition s D f u) = (D.map u).comp f := by
  have hc : Continuous (fun z : B →ₐ[ℂ] ℂ => z.comp f) :=
    continuous_character.mpr fun a => eval_continuous (f a)
  have ht : Tendsto (fun u => (D.map u).comp f) (𝓝 (coordinates t y)) (𝓝 x) := by
    simpa only [D.centre,h] using (hc.tendsto _).comp (D.map.continuousAt D.mem).tendsto
  filter_upwards [ht.eventually C.inverse_eq,
    ht.eventually (C.map.open_target.eventually_mem C.target)] with u he hm
  rw [transition,← he,C.map.right_inv hm]

include C in
theorem transition_injective [Mono (sp f.toRingHom)] (h : y.comp f = x) :
    Function.Injective (fderiv ℂ (transition s D f) (coordinates t y)) := by
  intro v w hvw
  have he : tangent D v = tangent D w := by
    apply sp_inj
    apply (cancel_mono (sp f.toRingHom)).mp
    rw [sp_comp,sp_comp]
    apply congrArg sp
    apply RingHom.ext
    intro a
    refine TrivSqZeroExt.ext rfl ?_
    let g := transition s D f
    let u := coordinates t y
    have hu : g u = coordinates s x := by rw [show g u = coordinates s ((D.map u).comp f) from rfl,
      show D.map u = y from D.centre,h]
    have hc : AnalyticAt ℂ (fun z => C.map z a) (g u) := hu.symm ▸ C.value a
    have hd := hc.differentiableAt.hasFDerivAt.comp u
      (transition_analytic (s := s) D f).differentiableAt.hasFDerivAt
    have hh := hd.congr_of_eventuallyEq (f₁ := fun z => D.map z (f a))
      ((transition_eq C D f h).mono fun _ hz => DFunLike.congr_fun hz.symm a)
    change fderiv ℂ (fun z => D.map z (f a)) u v = fderiv ℂ (fun z => D.map z (f a)) u w
    rw [hh.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hvw]
  funext j
  rw [← tangent_coord D v,← tangent_coord D w,he]

end Submanifold
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
