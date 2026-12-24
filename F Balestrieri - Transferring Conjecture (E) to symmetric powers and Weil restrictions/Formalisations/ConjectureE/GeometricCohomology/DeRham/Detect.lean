import ConjectureE.GeometricCohomology.DeRham.Variety

/-! # Detecting immersion by one system of analytic coordinates -/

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

theorem detect_tangent {α : (Fin m → ℂ) → (Fin m → ℂ)}
    {β : (Fin n → ℂ) → (Fin n → ℂ)} {G : (Fin m → ℂ) → (Fin n → ℂ)}
    {H : (Fin m → ℂ) → (Fin n → ℂ)} {z : Fin m → ℂ}
    (hα : AnalyticAt ℂ α z) (hg : AnalyticAt ℂ G (α z))
    (hβ : AnalyticAt ℂ β (G (α z))) (he : β ∘ (G ∘ α) =ᶠ[𝓝 z] H)
    (hi : Function.Injective (fderiv ℂ H z)) :
    Function.Injective (fderiv ℂ G (α z)) := by
  let L := fderiv ℂ G (α z)
  let M := fderiv ℂ α z
  have hm : Function.Injective (L.comp M) := by
    intro u v huv
    apply hi
    have hh := hβ.differentiableAt.hasFDerivAt.comp z
      (hg.differentiableAt.hasFDerivAt.comp z hα.differentiableAt.hasFDerivAt)
    rw [← he.fderiv_eq,hh.fderiv]
    exact congrArg (fderiv ℂ β (G (α z))) huv
  have hs : Function.Surjective M :=
    (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp (fun _ _ he =>
      hm (congrArg L he))
  intro u v huv
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  exact congrArg M (hm huv)

variable (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = sp (algebraMap ℂ A))
    (i : Y ⟶ X) (hi : i ≫ p = q)
    (k : Spec (.of B) ⟶ Y)
    (hk : k ≫ q = sp (algebraMap ℂ B))
    {a : SmoothAtlas p n} {b : SmoothAtlas q m}

theorem point_holomorphic (D : CoordinateChart t y) :
    Holomorphic (morphism ∘ (point k hk ∘ D.map)) (coordinates t y) :=
  ⟨.of B,k,fun z => (D.map z).toRingHom,Eventually.of_forall fun _ => rfl,D.value⟩

theorem chart_factor (D : CoordinateChart t y) (hb : CompatibleAtlas b) :
    let w := point k hk y
    let α := (b.chart w).symm ∘ point k hk ∘ D.map
    let z := coordinates t y
    AnalyticAt ℂ α z ∧ α z = b.centre w ∧
      ∀ᶠ u in 𝓝 z, b.chart w (α u) = point k hk (D.map u) := by
  let w := point k hk y
  let z := coordinates t y
  have hd := point_holomorphic k hk D
  have he : (point k hk ∘ D.map) z = w := congrArg (point k hk) D.centre
  have ho : (point k hk ∘ D.map) z ∈ (b.chart w).target := he.symm ▸ b.mem w
  exact ⟨(hb w _ (b.centre_mem w)).inverse hd (he.trans (b.chart_centre w).symm),
    congrArg (b.chart w).symm he,
    ((hd.continuousAt_over rfl).eventually ((b.chart w).open_target.eventually_mem ho)).mono
      fun _ h => (b.chart w).right_inv h⟩

end Submanifold
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
