import ConjectureE.ComparisonTheory.TransferRegular
import ConjectureE.GeometricCohomology.Jets.Continuation
import Mathlib.Topology.LocallyConstant.Basic

/-! # Locally constant continuation of regular sheet sums -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace System

variable {A : System.{u} X} {B : System.{v} Y} {C : System.{w} Z} {π : X → Y}

namespace FiniteMap

variable (h : FiniteMap π) {K : Type} [AddCommGroup K]

open Jet.Meridian

variable {j : Z → Y}

/-- Local structure on the base of a branched covering. -/
structure RegularLocus (π : X → Y) (j : Z → Y) : Prop where
  continuous : Continuous j
  basis : ConnectedBasis j
  etale : IsLocalHomeomorphOn π (π ⁻¹' Set.range j)

def At (h : FiniteMap π) (j : Z → Y) (y : Y) (s : X → K) (c : K) : Prop :=
  ∃ u : X → K, (∀ x, π x = y → ∀ᶠ z in 𝓝 x, u z = s x) ∧
    ∀ᶠ w in 𝓝 y, w ∈ Set.range j → h.sum w u = c

variable {h} (l : RegularLocus π j) {s t : X → K} {y : Y} {a b : K}

include l in
theorem At.unique (ha : h.At j y s a) (hb : h.At j y s b) : a = b := by
  obtain ⟨u,hu,hu'⟩ := ha
  obtain ⟨v,hv,hv'⟩ := hb
  have he := h.closed.eventually_nhds_fiber (p := fun x => u x = v x) y (by
    intro x hx
    filter_upwards [hu x hx,hv x hx] with z h₁ h₂ using h₁.trans h₂.symm)
  obtain ⟨x,hx,hx',hx''⟩ := l.basis.meet (inter_mem hu' (inter_mem hv' he))
  exact (hx (Set.mem_range_self x)).symm.trans
    ((h.sum_eq _ u v hx'').trans (hx' (Set.mem_range_self x)))

omit [TopologicalSpace Z] in
theorem At.add (ha : h.At j y s a) (hb : h.At j y t b) : h.At j y (s+t) (a+b) := by
  obtain ⟨u,hu,hu'⟩ := ha
  obtain ⟨v,hv,hv'⟩ := hb
  refine ⟨u+v,fun x hx => ?_,?_⟩
  · filter_upwards [hu x hx,hv x hx] with z h₁ h₂ using congrArg₂ (·+·) h₁ h₂
  · filter_upwards [hu',hv'] with w hw hw'
    intro hz
    rw [sum_add,hw hz,hw' hz]

omit [TopologicalSpace Z] in
theorem At.congr (ha : h.At j y s a) (he : ∀ x, π x = y → s x = t x) : h.At j y t a := by
  obtain ⟨u,hu,hu'⟩ := ha
  exact ⟨u,fun x hx => by rw [← he x hx]; exact hu x hx,hu'⟩

omit [TopologicalSpace Z] in
theorem At.regular (ha : h.At j y s a)
    (hs : ∀ x, π x = y → ∀ᶠ z in 𝓝 x, s z = s x) :
    ∀ᶠ w in 𝓝 y, h.At j w s a := by
  obtain ⟨u,hu,hu'⟩ := ha
  have he := h.closed.eventually_nhds_fiber (p := fun x => ∀ᶠ z in 𝓝 x, u z = s x) y (by
    intro x hx
    filter_upwards [hs x hx,eventually_eventually_nhds.mpr (hu x hx)] with z hz hz'
    rw [hz]
    exact hz')
  filter_upwards [he,eventually_eventually_nhds.mpr hu'] with w hw hw' using ⟨u,hw,hw'⟩

variable (h) [T2Space X]

include l in
theorem sum_continues (y : Y) (s : X → K)
    (hs : ∀ x, π x = y → ∀ᶠ z in 𝓝 x, s z = s x) :
    ∃ c, ∀ᶠ w in 𝓝 y, w ∈ Set.range j → h.sum w s = c := by
  have he := h.closed.eventually_nhds_fiber (p := fun x => ∀ᶠ z in 𝓝 x, s z = s x) y (by
    intro x hx
    filter_upwards [hs x hx,eventually_eventually_nhds.mpr (hs x hx)] with z hz hz'
    rw [hz]
    exact hz')
  obtain ⟨V,hV,hv,hc⟩ := l.basis y _ he
  let t (a : j ⁻¹' V) := h.sum (j a.val) s
  have ht : IsLocallyConstant t := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have hl := l.etale.mono (Set.preimage_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self a.val)))
    exact (l.continuous.comp continuous_subtype_val).continuousAt.eventually
      (h.eventual_sum (j a.val) s hl (hv a.property))
  haveI : PreconnectedSpace (j ⁻¹' V) := isPreconnected_iff_preconnectedSpace.mp hc.isConnected.isPreconnected
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨h.sum (j x) s,?_⟩
  filter_upwards [hV] with w hw
  rintro ⟨z,rfl⟩
  exact ht.apply_eq_of_preconnectedSpace ⟨z,hw⟩ ⟨x,hx⟩

include l in
theorem exists_trace (y : Y) (s : X → K) : ∃ c, h.At j y s c := by
  obtain ⟨u,hu⟩ := patch (A := constant X K) (h.finite y) (fun x _ _ => s x)
  obtain ⟨c,hc⟩ := h.sum_continues l y u (by
    intro x hx
    filter_upwards [hu x hx] with z hz using hz.trans (hu x hx).self_of_nhds.symm)
  exact ⟨c,u,hu,hc⟩

end FiniteMap

end System

end Godement
end
end ConjectureE.GeometricCohomology
