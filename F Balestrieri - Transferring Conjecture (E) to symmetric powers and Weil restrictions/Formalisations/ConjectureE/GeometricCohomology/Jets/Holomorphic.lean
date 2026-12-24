import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Holomorphic changes of coordinates -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter
namespace Morse

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A biholomorphic change of coordinates at a point. Both analytic conditions
persist on neighbourhoods of the indicated points. -/
structure BiholomorphicAt (f : OpenPartialHomeomorph E F) (x : E) : Prop where
  mem : x ∈ f.source
  analytic : AnalyticAt ℂ f x
  inverse : AnalyticAt ℂ f.symm (f x)

namespace BiholomorphicAt
variable {f : OpenPartialHomeomorph E F} {g : OpenPartialHomeomorph F G} {x : E} {y : F}

theorem symm (hf : BiholomorphicAt f x) : BiholomorphicAt f.symm (f x) :=
  ⟨f.map_source hf.mem,hf.inverse,by rw [f.left_inv hf.mem]; exact hf.analytic⟩

theorem at_image (hf : BiholomorphicAt f x) (he : f x = y) : BiholomorphicAt f.symm y :=
  he ▸ hf.symm

theorem left (hf : BiholomorphicAt f x) : ∀ᶠ z in 𝓝 x, f.symm (f z) = z :=
  (f.open_source.eventually_mem hf.mem).mono fun _ hz => f.left_inv hz

end BiholomorphicAt

open Module
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem local_inverse {f : E → F} {x : E} {L : E →L[ℂ] F}
    (hf : AnalyticAt ℂ f x) (hL : HasFDerivAt f L x)
    (hi : Function.Injective L) (hd : finrank ℂ E = finrank ℂ F) :
    ∃ e : OpenPartialHomeomorph E F, (⇑e : E → F) = f ∧ BiholomorphicAt e x := by
  haveI := FiniteDimensional.complete ℂ E
  let i := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (i : E →L[ℂ] F) x := by
    have H := hf.hasStrictFDerivAt
    rw [hL.fderiv] at H
    exact H
  let e := hs.toOpenPartialHomeomorph f
  have hm : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e,rfl,hm,hf,e.analyticAt_symm (i := i) (e.map_source hm) ?_ ?_⟩
  · rw [e.left_inv hm]
    exact hf
  · rw [e.left_inv hm]
    exact hL.fderiv

variable [FiniteDimensional ℂ G]

theorem fibred_inverse {f : E × F → G} {x : E × F} {L : E × F →L[ℂ] G}
    (hf : AnalyticAt ℂ f x) (hL : HasFDerivAt f L x)
    (hi : ∀ v, L (0,v) = 0 → v = 0) (hd : finrank ℂ F = finrank ℂ G) :
    ∃ e : OpenPartialHomeomorph (E × F) (E × G), (⇑e : E × F → E × G) =
      (fun z => (z.1,f z)) ∧ BiholomorphicAt e x := by
  apply local_inverse (analyticAt_fst.prod hf) (hasFDerivAt_fst.prodMk hL)
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    obtain ⟨rfl,hv⟩ : u = 0 ∧ L (u,v) = 0 := Prod.mk.inj h
    rw [hi v hv]
    rfl
  · rw [finrank_prod,finrank_prod,hd]

/-- Holomorphic implicit function with uniqueness in a neighbourhood. -/
theorem implicit_section {f : E × F → G} {a : E} {b : F} {L : E × F →L[ℂ] G}
    (hf : AnalyticAt ℂ f (a,b)) (hL : HasFDerivAt f L (a,b))
    (hi : ∀ v, L (0,v) = 0 → v = 0) (hd : finrank ℂ F = finrank ℂ G) :
    ∃ g : E → F, AnalyticAt ℂ g a ∧ g a = b ∧
      (∀ᶠ u in 𝓝 a, f (u,g u) = f (a,b)) ∧
      ∀ᶠ z in 𝓝 (a,b), f z = f (a,b) → z.2 = g z.1 := by
  obtain ⟨e,he,h⟩ := fibred_inverse hf hL hi hd
  let c := f (a,b)
  have he' : e (a,b) = (a,c) := by rw [he]
  have h' := h.at_image he'
  let g (u : E) := (e.symm (u,c)).2
  have ha : AnalyticAt ℂ (fun u : E => (u,c)) a := analyticAt_id.prod analyticAt_const
  have h₀ : e.symm (a,c) = (a,b) := by rw [← he',e.left_inv h.mem]
  refine ⟨g,analyticAt_snd.comp (h'.analytic.comp (f := fun u => (u,c)) ha),by simp [g,h₀],?_,?_⟩
  · filter_upwards [ha.continuousAt.eventually h'.left] with u hu
    change e (e.symm (u,c)) = (u,c) at hu
    rw [he] at hu
    obtain ⟨hl,hr⟩ := Prod.mk.inj hu
    change f (u,(e.symm (u,c)).2) = c
    exact (congrArg f (show (u,(e.symm (u,c)).2) = e.symm (u,c) by
      conv_lhs => lhs; rw [← hl])).trans hr
  · filter_upwards [h.left] with z hz hs
    simp only [he,hs] at hz
    exact congrArg Prod.snd hz.symm

end Morse

end
end ConjectureE.GeometricCohomology.Jet
