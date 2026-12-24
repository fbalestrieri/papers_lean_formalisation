import ConjectureE.GeometricCohomology.Restriction.AnalyticFrames

/-! # Affine coordinates normalized at a prescribed pivot -/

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

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
variable {hj : j ≫ projectiveStructure ℂ n = p} {l t : Fin (n+1)}

theorem normalized_chart [h : SmoothOfRelativeDimension m p]
    {x : Pt p} (hx : x ∈ patch hj l) :
    ∃ (R : CommRingCat.{0}) (a : Spec R ⟶ X) (c : ℂ →+* R)
      (v : Idx → R) (hv : v l = 1),
      IsOpenImmersion a ∧ support x ∈ Set.range a ∧ a ≫ p = sp c ∧
        a ≫ j = affinePoint c v l hv ∧ c.IsStandardSmoothOfRelativeDimension m := by
  let t := parameterChart ℂ l
  let z := (parameterHomeo l).symm (overMap j hj x)
  have he : morphism x ≫ j = sp (MvPolynomial.eval z) ≫ t :=
    (congrArg morphism ((parameterHomeo l).right_inv hx).symm).trans (parameter_eq _ _)
  let y := pullback.lift _ _ he
  let b := pullback.fst j t
  haveI := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) h b
  let ξ := IsLocalRing.closedPoint ℂ
  obtain ⟨R,a,c,ha,⟨w,hw⟩,hp,hc⟩ := SmoothDimension.standard_chart
    (n := m) (b ≫ p) (y ξ)
  obtain ⟨g,hg⟩ := sp_surjective (a ≫ pullback.snd j t)
  let r := g.comp MvPolynomial.C
  have h₁ : (a ≫ b) ≫ p = sp c := by rw [Category.assoc]; exact hp
  have h₂ : (a ≫ b) ≫ j = sp g ≫ t := by
    rw [hg,Category.assoc,Category.assoc,← pullback.condition]
  have h₃ : c = r := by
    apply sp_inj
    rw [← h₁,← hj,← Category.assoc,h₂,Category.assoc,parameterChart_over,ground,sp_comp]
    rfl
  subst c
  refine ⟨R,a ≫ b,r,g ∘ GeometricCohomology.coordinates l MvPolynomial.X,by simp,
    inferInstance,⟨w,?_⟩,h₁,?_,hc⟩
  · rw [Scheme.Hom.comp_apply,hw,← Scheme.Hom.comp_apply,show y ≫ b = _ from pullback.lift_fst ..]
  rw [h₂]
  exact affinePoint_natural _ _ _ _ _

theorem value_chart {x : Pt p} (hx : x ∈ patch hj l)
    {a : Spec (.of A) ⟶ X} {c : ℂ →+* A}
    {v : Idx → A} {hv : v l = 1} (he : a ≫ j = affinePoint c v l hv)
    {e : A →+* ℂ} (ha : morphism x = sp e ≫ a) :
    value hj l F x = e (MvPolynomial.eval₂Hom c v F) := by
  have hx' := ratio_point hx
  rw [ha,Category.assoc,he,sp,affinePoint_natural] at hx'
  have hu : e.comp c = RingHom.id ℂ := by
    apply sp_inj
    rw [sp,sp,← affinePoint_over (e.comp c) (e ∘ v) l (by simp [hv]),hx',affinePoint_over]
  rw [eval_comp,affinePoint_injective hx',hu]
  rfl

theorem coordinate_of_derivation [Algebra ℂ A]
    {a : Spec (.of A) ⟶ X} [IsOpenImmersion a]
    (ha : a ≫ p = sp (algebraMap ℂ A))
    (hd : SmoothOfRelativeDimension (m+1) (sp (algebraMap ℂ A)))
    {x : Pt p} (e : A →ₐ[ℂ] ℂ) (hx : morphism x = sp e.toRingHom ≫ a) (f : A)
    (δ : Derivation ℂ A A) (hδ : e (δ f) ≠ 0) {U : Set (Pt p)} (hu : U ∈ 𝓝 x)
    (F : Pt p → ℂ) (hF : ∀ y ∈ U, ∀ b : A →+* ℂ, morphism y = sp b ≫ a → F y = b f) :
    Coordinate (arcs p) F x := by
  let ψ := (MvPolynomial.aeval (R := ℂ) (fun _ : Fin 1 => f)).toRingHom
  let ε := (e (δ f))⁻¹ • δ
  have he (i j : Fin 1) : e (ε f) = if i = j then 1 else 0 := by
    rw [if_pos (Subsingleton.elim _ _)]
    simp [ε,smul_eq_mul,hδ]
  have h : DimAt m (sp ψ) (sp e.toRingHom (IsLocalRing.closedPoint ℂ)) :=
    Jet.dimension_at_coordinates e _ (fun _ => ε) he hd
  obtain ⟨W,t,ht,⟨y,hy⟩,h⟩ := h
  obtain ⟨R,b,g,hb,⟨w,hw⟩,hg,hg'⟩ := SmoothDimension.standard_chart
    (n := m) (t ≫ sp ψ) y
  obtain ⟨v,hv⟩ := sp_surjective (b ≫ t)
  have heq : v.comp ψ = g := by
    apply sp_inj
    rw [← sp_comp,hv,Category.assoc,hg]
  letI : Algebra ℂ R := (g.comp MvPolynomial.C).toAlgebra
  have hc : (b ≫ t) ≫ a ≫ p = sp (algebraMap ℂ R) := by
    rw [ha,← hv,sp_comp]
    change sp _ = sp (g.comp MvPolynomial.C)
    rw [← heq,RingHom.comp_assoc]
    exact congrArg sp (congrArg (RingHom.comp v)
      (MvPolynomial.aeval (R := ℂ) (fun _ : Fin 1 => f)).comp_algebraMap.symm)
  obtain ⟨u,h₁,h₂⟩ := relative_coordinates (A := R) g hg' rfl
  have hvx : support x ∈ Set.range ((b ≫ t) ≫ a) := by
    refine ⟨w,?_⟩
    change _ = morphism x _
    rw [hx,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hw,hy,Scheme.Hom.comp_apply]
  obtain ⟨D,hD,hm,h'⟩ := character_chart (A := R) ((b ≫ t) ≫ a)
    (by rw [Category.assoc]; exact hc) x hvx _ h₁
  refine ⟨m+1,D,⟨Fin.natAdd m 0,false⟩,arcs_chart hD,hm,?_⟩
  filter_upwards [hu,D.open_target.mem_nhds hm] with y hy hm
  obtain ⟨q,hq,hq'⟩ := h' _ (D.map_target hm)
  rw [D.right_inv hm,← hv,← Category.assoc,sp_comp] at hq
  rw [hF _ hy _ hq]
  have H := congrFun hq' (Fin.natAdd m 0)
  change q (u _) = _ at H
  rw [h₂,← heq,RingHom.comp_apply] at H
  simp only [ψ,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at H
  exact H
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
