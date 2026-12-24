import ConjectureE.GeometricCohomology.Restriction.ArcParameter

/-! # Holomorphic dependence of interval integrals -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

variable {A : Arcs M} {a b : ℝ}

local instance (a b : ℝ) : CompactSpace (Set.uIcc a b) := isCompact_iff_compactSpace.mp isCompact_uIcc

def extendInterval (f : C(Set.uIcc a b,ℂ)) : ℝ → ℂ :=
  Function.extend Subtype.val f 0

theorem extendInterval_apply (f : C(Set.uIcc a b,ℂ)) (t : ℝ) (ht : t ∈ Set.uIcc a b) :
    extendInterval f t = f ⟨t,ht⟩ :=
  Subtype.val_injective.extend_apply _ _ ⟨t,ht⟩

theorem extendInterval_cont (f : C(Set.uIcc a b,ℂ)) : ContinuousOn (extendInterval f) (Set.uIcc a b) :=
  continuousOn_iff_continuous_restrict.mpr (by
    rw [show (Set.uIcc a b).restrict (extendInterval f) = f from
      funext fun t => extendInterval_apply f t t.property]
    exact f.continuous)

def intLine (a b : ℝ) : C(Set.uIcc a b,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (show C(Set.uIcc a b,ℂ) →ₗ[ℂ] ℂ from
    { toFun := fun f => ∫ t : ℝ in a..b, extendInterval f t
      map_add' := by
        intro f g
        rw [← intervalIntegral.integral_add (extendInterval_cont f).intervalIntegrable
          (extendInterval_cont g).intervalIntegrable]
        exact intervalIntegral.integral_congr (fun t ht => by
          simp only [extendInterval_apply _ t ht,ContinuousMap.add_apply])
      map_smul' := by
        intro c f
        rw [RingHom.id_apply,← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr (fun t ht => by
          simp only [extendInterval_apply _ t ht,ContinuousMap.smul_apply]) })
    |b-a| (fun f => by
      rw [mul_comm]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [extendInterval_apply _ t (Set.uIoc_subset_uIcc ht)]
      exact f.norm_coe_le_norm _)

theorem intLine_apply {u : C(Set.uIcc a b,ℂ)} {f : ℝ → ℂ} (h : ∀ t, u t = f t) :
    intLine a b u = ∫ t : ℝ in a..b, f t := by
  change (∫ t : ℝ in a..b, extendInterval u t) = _
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [extendInterval_apply _ t ht]
  exact h ⟨t,ht⟩

theorem holAt_integral {f : M → ℝ → ℂ} (hs : s ∈ 𝓝 x)
    (hc : ContinuousOn (Function.uncurry f) (s ×ˢ Set.uIcc a b))
    (h : ∀ t ∈ Set.uIcc a b, Hol A (fun y => f y t) s) :
    HolAt A (fun y => ∫ t : ℝ in a..b, f y t) x := by
  refine holAt_functional (intLine a b) (f := fun y t => f y t.val) hs ?_
    (fun t => h t t.property) (fun y _ _ hu => intLine_apply hu)
  exact hc.comp (f := fun p : M × Set.uIcc a b => (p.1,p.2.val)) (by fun_prop)
    (fun p hp => ⟨hp.1,p.2.property⟩)

theorem deriv_integral {f : ℂ → ℝ → ℂ} {f' : ℝ → ℂ} {U : Set ℂ} {z : ℂ}
    (ho : IsOpen U) (hz : z ∈ U)
    (hc : ContinuousOn (Function.uncurry f) (U ×ˢ Set.uIcc a b))
    (h : ∀ t ∈ Set.uIcc a b, DifferentiableOn ℂ (fun w => f w t) U)
    (hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun w => f w t) (f' t) z) :
    HasDerivAt (fun w => ∫ t : ℝ in a..b, f w t) (∫ t : ℝ in a..b, f' t) z := by
  let V := Set.uIcc a b
  let u : C(U × V,ℂ) := ⟨fun p => f p.1 p.2,
    hc.comp_continuous (f := fun p : U × V => (p.1.val,p.2.val))
      (by fun_prop) (fun p => ⟨p.1.property,p.2.property⟩)⟩
  let F : ℂ → C(V,ℂ) := Function.extend Subtype.val u.curry 0
  have he (y : U) : F y.val = u.curry y := Subtype.val_injective.extend_apply _ _ y
  have hf : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_restrict,show U.restrict F = u.curry from funext he]
    exact u.curry.continuous
  have H (y) (hy : y ∈ U) (t : V) : F y t = f y t :=
    DFunLike.congr_fun (he ⟨y,hy⟩) t
  have hF : DifferentiableOn ℂ F U := analytic_family ho hf (fun t =>
    (h t t.property).congr (fun w hw => H w hw t))
  have h₁ := (hF.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h₂ (t : V) : deriv F z t = f' t := by
    let L : C(V,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
    exact (L.hasFDerivAt.comp_hasDerivAt z h₁).unique
      ((hd _ t.property).congr_of_eventuallyEq ((ho.eventually_mem hz).mono
        fun w hw => H _ hw t))
  rw [← intLine_apply (a := a) (b := b) h₂]
  exact ((intLine a b).hasFDerivAt.comp_hasDerivAt z h₁).congr_of_eventuallyEq
    ((ho.eventually_mem hz).mono fun w hw => (intLine_apply (a := a) (b := b) (H w hw)).symm)

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
