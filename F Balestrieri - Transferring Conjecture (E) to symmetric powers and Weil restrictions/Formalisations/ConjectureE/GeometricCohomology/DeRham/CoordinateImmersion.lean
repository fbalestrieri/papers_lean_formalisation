import ConjectureE.GeometricCohomology.DeRham.Detect
import ConjectureE.GeometricCohomology.SingularChartTangents

/-! # Tangent injectivity for compatible holomorphic atlases -/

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

open Lefschetz.Analytic DeRham
open scoped ContDiff
variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField} {m n : ℕ}

namespace Submanifold

variable [Algebra ℂ A] [Algebra ℂ B]
    {s : Fin n → A} {t : Fin m → B} {x : A →ₐ[ℂ] ℂ} {y : B →ₐ[ℂ] ℂ}

def ImmersiveAt (a : SmoothAtlas p n) (b : SmoothAtlas q m) (F : points q ⟶ points p)
    (w : Pt q) : Prop :=
  Function.Injective (fderiv ℂ (mapInChart b a F w (F w)) (b.centre w))

variable (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = sp (algebraMap ℂ A))
    (i : Y ⟶ X) (hi : i ≫ p = q)
    (k : Spec (.of B) ⟶ Y)
    (hk : k ≫ q = sp (algebraMap ℂ B))
    {a : SmoothAtlas p n} {b : SmoothAtlas q m}

omit [IsOpenImmersion j] in
theorem point_map (f : A →ₐ[ℂ] B) (hf : k ≫ i = sp f.toRingHom ≫ j)
    (v : B →ₐ[ℂ] ℂ) : morphism (overMap i hi (point k hk v)) =
      sp (v.comp f).toRingHom ≫ j := by
  change (sp v.toRingHom ≫ k) ≫ i = sp (v.toRingHom.comp f.toRingHom) ≫ j
  rw [Category.assoc,hf,← Category.assoc,sp_comp]

theorem coordinate_immersion (C : CoordinateChart s x) (D : CoordinateChart t y)
    (f : A →ₐ[ℂ] B) [Mono (sp f.toRingHom)] (h : y.comp f = x)
    (hf : k ≫ i = sp f.toRingHom ≫ j) (ha : CompatibleAtlas a) (hb : CompatibleAtlas b) :
    ImmersiveAt a b (analyticMap i hi) (point k hk y) := by
  let w := point k hk y
  let z := coordinates t y
  let l := overMap i hi w
  let α := (b.chart w).symm ∘ point k hk ∘ D.map
  let G := mapInChart b a (analyticMap i hi) w l
  obtain ⟨hα,hz,he⟩ := chart_factor k hk D hb
  change α z = b.centre w at hz
  have hc : G (b.centre w) = a.centre l := by
    change (a.chart l).symm (overMap i hi (b.chart w (b.centre w))) = _
    rw [b.chart_centre]
  have hg : AnalyticAt ℂ G (b.centre w) := analytic_transition i hi ha hb _ _ _
    (b.centre_mem w) (by rw [b.chart_centre]; exact a.mem l)
  have he' : G (α z) = a.centre l := (congrArg G hz).trans hc
  have hm : morphism (a.chart l (a.centre l)) = sp (y.comp f).toRingHom ≫ j := by
    rw [a.chart_centre]
    exact point_map j i hi k hk f hf y
  obtain ⟨r,hr,hr'⟩ := (ha l _ (a.centre_mem l)).regular.in_chart j ⟨_,hm⟩
  let β := fun u => r u ∘ s
  have hβ : AnalyticAt ℂ β (a.centre l) := AnalyticAt.pi fun j => hr' (s j)
  change Function.Injective (fderiv ℂ G (b.centre w))
  rw [← show α z = b.centre w from hz]
  apply detect_tangent hα (show AnalyticAt ℂ G (α z) from hz.symm ▸ hg)
    (show AnalyticAt ℂ β (G (α z)) from he'.symm ▸ hβ) _ (transition_injective C D f h)
  have hu : Tendsto (G ∘ α) (𝓝 z) (𝓝 (a.centre l)) := by
    rw [← he']
    exact ((show AnalyticAt ℂ G (α z) from hz.symm ▸ hg).comp hα).continuousAt
  have ht : Tendsto (overMap i hi ∘ point k hk ∘ D.map) (𝓝 z) (𝓝 l) := by
    have H := (overMap_continuous i hi).continuousAt.comp
      ((point_holomorphic k hk D).continuousAt_over rfl)
    simpa only [Function.comp_apply,D.centre] using H.tendsto
  filter_upwards [hu.eventually hr,he,ht.eventually
    ((a.chart l).open_target.eventually_mem (a.mem l))] with u hu heu htu
  have e : a.chart l (G (α u)) = overMap i hi (point k hk (D.map u)) := by
    change a.chart l ((a.chart l).symm (overMap i hi (b.chart w (α u)))) = _
    rw [show b.chart w (α u) = _ from heu]
    exact (a.chart l).right_inv htu
  change morphism (a.chart l (G (α u))) = sp (r (G (α u))) ≫ j at hu
  rw [e,point_map j i hi k hk f hf] at hu
  have heq := sp_inj ((cancel_mono j).mp hu)
  exact congrArg (fun R : A →+* ℂ => R ∘ s) heq.symm

end Submanifold
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
