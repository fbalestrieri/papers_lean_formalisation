import ConjectureE.GeometricCohomology.Restriction.ChartTangents
import ConjectureE.GeometricCohomology.Restriction.AffineCharacters

/-! # Affine characters give an immersion in étale coordinates -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable [Algebra ℂ A] [Algebra ℂ B] {t : Fin m → B} {e : B →ₐ[ℂ] ℂ}
  (C : CoordinateChart t e)
  (f : A →ₐ[ℂ] B) [IsOpenImmersion (sp f.toRingHom)] {s : Fin n → A}

include C in
theorem affine_chart_immersion (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s)) :
    ∃ D : OpenPartialHomeomorph (Fin m → ℂ) (A →ₐ[ℂ] ℂ),
      0 ∈ D.source ∧ D 0 = e.comp f ∧ AnalyticAt ℂ (affineMap s ∘ D) 0 ∧
        Function.Injective (fderiv ℂ (affineMap s ∘ D) 0) := by
  let z := coords t e
  let u := (Homeomorph.addRight z).toOpenPartialHomeomorph
  have hu : u 0 = z := zero_add _
  haveI : Nonempty (B →ₐ[ℂ] ℂ) := ⟨e⟩
  let d := IsOpenEmbedding.toOpenPartialHomeomorph _ (restrict_open f)
  let D := u.trans (C.map.trans d)
  let g (x : Fin m → ℂ) := coords s ((C.map x).comp f)
  have hg : AnalyticAt ℂ g z := AnalyticAt.pi fun j => C.value (f (s j))
  have hi : Function.Injective (fderiv ℂ g z) := by
    intro v w h
    refine tangent_detect C f hs (fun j => ?_)
    change fderiv ℂ (fun x => g x j) z v = fderiv ℂ (fun x => g x j) z w
    rw [fderiv_apply hg.differentiableAt]
    exact congrFun h j
  have ha : AnalyticAt ℂ u 0 := analyticAt_id.add analyticAt_const
  have hd : HasFDerivAt u (ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id _).add_const z
  have hf : affineMap s ∘ D = toEuclidean n ∘ g ∘ u := rfl
  refine ⟨D,?_,?_,?_,?_⟩
  · have hm : z ∈ (C.map.trans d).source := by
      refine ⟨C.mem,?_⟩
      change C.map z ∈ d.source
      rw [show d.source = Set.univ from IsOpenEmbedding.toOpenPartialHomeomorph_source ..]
      exact Set.mem_univ _
    exact ⟨Set.mem_univ _,show u 0 ∈ _ by rw [hu]; exact hm⟩
  · change (C.map (u 0)).comp f = _
    rw [hu,show C.map z = e from C.centre]
  · rw [hf]
    exact ((toEuclidean n).analyticAt _).comp
      ((show AnalyticAt ℂ g (u 0) by rw [hu]; exact hg).comp ha)
  · rw [hf]
    have he := (show DifferentiableAt ℂ g (u 0) by rw [hu]; exact hg.differentiableAt)
    rw [((toEuclidean n).hasFDerivAt.comp 0 (he.hasFDerivAt.comp 0 hd)).fderiv,hu]
    exact (toEuclidean n).injective.comp hi

theorem standard_chart_at [SmoothOfRelativeDimension m p] (x : Pt p) :
    ∃ (B : CommRingCat.{0}) (_ : Algebra ℂ B)
      (i : Spec B ⟶ X) (hi : i ≫ p = sp (algebraMap ℂ B))
      (e : B →ₐ[ℂ] ℂ) (t : Fin m → B),
      IsOpenImmersion i ∧ point i hi e = x ∧ Nonempty (CoordinateChart t e) := by
  obtain ⟨B,i,b,ho,hx,hb,h⟩ := SmoothDimension.standard_chart (n := m) p (support x)
  letI : Algebra ℂ B := b.toAlgebra
  obtain ⟨e,he⟩ := point_morphism (A := B) i hb x hx
  obtain ⟨g,hg,hg'⟩ := h.exists_etale_mvPolynomial
  let ψ : Polys m →ₐ[ℂ] B := ⟨g,DFunLike.congr_fun hg⟩
  refine ⟨B,inferInstance,i,hb,e,ψ ∘ MvPolynomial.X,ho,he,etale_coordinates _ ?_ _⟩
  rw [← MvPolynomial.aeval_unique ψ]
  exact hg'

theorem smooth_affine_immersion [SmoothOfRelativeDimension m (sp (algebraMap ℂ A))]
    (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s)) (x : A →ₐ[ℂ] ℂ) :
    ∃ D : OpenPartialHomeomorph (Fin m → ℂ) (A →ₐ[ℂ] ℂ),
      0 ∈ D.source ∧ D 0 = x ∧ AnalyticAt ℂ (affineMap s ∘ D) 0 ∧
        Function.Injective (fderiv ℂ (affineMap s ∘ D) 0) := by
  let p := sp (algebraMap ℂ A)
  let y := point (𝟙 _) (show 𝟙 _ ≫ p = sp (algebraMap ℂ A) from Category.id_comp _) x
  obtain ⟨B,_,i,hi,e,t,ho,he,⟨C⟩⟩ := standard_chart_at (m := m) y
  obtain ⟨g,rfl⟩ := sp_surjective i
  have hc : g.comp (algebraMap ℂ A) = algebraMap ℂ B :=
    sp_inj ((sp_comp _ _).symm.trans hi)
  let f : A →ₐ[ℂ] B := ⟨g,DFunLike.congr_fun hc⟩
  have hx : e.comp f = x := by
    have H := congrArg morphism he
    change sp e.toRingHom ≫ sp g = sp x.toRingHom ≫ 𝟙 _ at H
    rw [sp_comp,Category.comp_id] at H
    have hx := fun a => DFunLike.congr_fun (sp_inj H) a
    exact DFunLike.ext _ _ hx
  rw [← hx]
  exact affine_chart_immersion C f hs

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
