import ConjectureE.ComparisonTheory.ComparisonLocal
import Mathlib.Topology.Compactness.Paracompact

/-! # Topological properties of smooth complex schemes -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open SmoothDimension TopologicalSpace Covering

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

theorem hausdorff [IsSeparated p] : T2Space (Pt p) := by
  let i := pullback.diagonal p
  have he : i ≫ productMap p p = p := by
    rw [show i = _ from rfl,productMap,← Category.assoc,pullback.diagonal_fst,Category.id_comp]
  have H : Set.diagonal (Pt p) = productPt p p ⁻¹' Set.range (overMap i he) := by
    ext z
    constructor
    · intro hz
      refine ⟨z.1,Subtype.ext ?_⟩
      change morphism z.1 ≫ pullback.diagonal p = morphism (productPt p p z)
      apply pullback.hom_ext
      · rw [Category.assoc,pullback.diagonal_fst,Category.comp_id,product_fst]
      · rw [Category.assoc,pullback.diagonal_snd,Category.comp_id,product_snd]
        exact congrArg morphism (show z.1 = z.2 from hz)
    · rintro ⟨x,hx⟩
      apply Subtype.ext
      change morphism z.1 = morphism z.2
      rw [← product_fst p p z,← product_snd p p z,← hx]
      change (morphism x ≫ pullback.diagonal p) ≫ _ =
        (morphism x ≫ pullback.diagonal p) ≫ _
      rw [Category.assoc,pullback.diagonal_fst,Category.assoc,pullback.diagonal_snd]
  apply t2_iff_isClosed_diagonal.mpr
  rw [H]
  exact (closed_embedding_over i he).isClosed_range.preimage (product_continuous p p)

theorem character_countable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    SecondCountableTopology (A →ₐ[ℂ] ℂ) := by
  obtain ⟨n,g,hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial (R := ℂ) (S := A)).mp
    inferInstance
  rw [MvPolynomial.aeval_unique g] at hg
  let t := g ∘ MvPolynomial.X
  choose P hP using hg
  let u := fun x : n → ℂ => fun a => MvPolynomial.eval x (P a)
  have hc : Continuous u := by
    refine continuous_pi fun a => ?_
    change Continuous (fun x => MvPolynomial.eval x (P a))
    induction P a using MvPolynomial.induction_on with
    | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
    | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
    | mul_X _ i h => simp only [map_mul,MvPolynomial.eval_X]; exact h.mul (continuous_apply i)
  let v := fun e : A →ₐ[ℂ] ℂ => e ∘ t
  have hv : Continuous v := continuous_pi fun i => eval_continuous (t i)
  have he : u ∘ v = asFunction := by
    funext e a
    have H := congrArg e (hP a)
    change e.comp (MvPolynomial.aeval (R := ℂ) t) (P a) = _ at H
    rw [MvPolynomial.comp_aeval,MvPolynomial.aeval_eq_eval] at H
    exact H
  exact (IsEmbedding.of_comp hv hc
    (by rw [he]; exact functions_closed.isEmbedding)).secondCountableTopology

theorem affine_chart [Smooth p] (x : X) :
    ∃ (A : CommRingCat) (i : Spec A ⟶ X) (c : ℂ →+* A) (m : ℕ),
      IsOpenImmersion i ∧ x ∈ Set.range i ∧ i ≫ p = sp c ∧
        c.IsStandardSmoothOfRelativeDimension m := by
  obtain ⟨V,u,m,hu,⟨z,hz⟩,hm⟩ := local_dimension p x
  obtain ⟨A,i,c,hi,⟨a,ha⟩,hc,hc'⟩ := standard_chart (n := m) (u ≫ p) z
  exact ⟨A,i ≫ u,c,m,inferInstance,⟨a,by rw [Scheme.Hom.comp_apply,ha,hz]⟩,
    (Category.assoc ..).trans hc,hc'⟩

theorem point_chart [Smooth p] (x : Pt p) :
    ∃ (m : ℕ) (C : OpenPartialHomeomorph (Fin m → ℂ) (Pt p)), x ∈ C.target := by
  obtain ⟨A,i,c,m,hi,hx,hf,hf'⟩ := affine_chart p (support x)
  letI : Algebra ℂ A := c.toAlgebra
  haveI := hf'.toAlgebra
  have he : i ≫ p = sp (algebraMap ℂ A) := hf
  obtain ⟨e,he'⟩ := point_morphism i he x hx
  haveI := e.toRingHom.domain_nontrivial
  haveI : Nonempty (A →ₐ[ℂ] ℂ) := ⟨e⟩
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  obtain ⟨C⟩ := frame_chart F e
  let V := IsOpenEmbedding.toOpenPartialHomeomorph _ (point_embedding i he)
  refine ⟨m,C.map.trans V,?_⟩
  have hc : coordinates F.t e ∈ (C.map.trans V).source := by
    refine ⟨C.mem,?_⟩
    change C.map (coordinates F.t e) ∈ V.source
    rw [show V.source = Set.univ from IsOpenEmbedding.toOpenPartialHomeomorph_source ..]
    exact Set.mem_univ _
  have H := (C.map.trans V).map_source hc
  have H' : (C.map.trans V) (coordinates F.t e) = x := (congrArg V C.centre).trans he'
  rwa [H'] at H

theorem contractible_local [Smooth p] : LocallyContractibleSpace (Pt p) := by
  haveI : StronglyLocallyContractibleSpace (Pt p) := by
    constructor
    intro x
    obtain ⟨m,C,hx⟩ := point_chart p x
    exact chart_contractible C hx
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem compact_local [Smooth p] : WeaklyLocallyCompactSpace (Pt p) := by
  constructor
  intro x
  obtain ⟨m,C,hx⟩ := point_chart p x
  have h := C.map_target hx
  obtain ⟨K,hK,hs,hi⟩ := exists_compact_subset C.open_source h
  have H := C.image_mem_nhds h (mem_interior_iff_mem_nhds.mp hs)
  rw [C.right_inv hx] at H
  exact ⟨_,hK.image_of_continuousOn (C.continuousOn.mono hi),H⟩

open TopologicalSpace

theorem countable [Smooth p] [QuasiCompact p] : SecondCountableTopology (Pt p) := by
  haveI : CompactSpace X := (quasiCompact_iff_compactSpace p).mp inferInstance
  have h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      SecondCountableTopology (support ⁻¹' (U : Set X) : Set (Pt p)) := by
    intro x
    obtain ⟨A,i,c,m,hi,hx,hf,hf'⟩ := affine_chart p x
    letI : Algebra ℂ A := c.toAlgebra
    haveI := hf'.toAlgebra
    have he : i ≫ p = sp (algebraMap ℂ A) := hf
    haveI : LocallyOfFiniteType (sp (algebraMap ℂ A)) := by rw [← he]; infer_instance
    haveI : Algebra.FiniteType ℂ A := RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
        (φ := CommRingCat.ofHom (algebraMap ℂ A))).mp inferInstance)
    haveI := character_countable (A := A)
    refine ⟨i.opensRange,hx,?_⟩
    change SecondCountableTopology (support ⁻¹' Set.range i : Set (Pt p))
    rw [← point_image i he]
    exact (point_embedding i he).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  choose U hu hU using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  let V (y : s) : Set (Pt p) := support ⁻¹' (U y : Set X)
  haveI (y : s) : SecondCountableTopology (V y) := hU y
  apply secondCountableTopology_of_countable_cover (U := V)
    (fun y => (U y).isOpen.preimage (continuous_support p))
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y,hy,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (support x)))
  exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hx⟩

theorem paracompact [Smooth p] [IsSeparated p] [QuasiCompact p] :
    ParacompactSpace (Pt p) := by
  haveI := hausdorff p
  haveI := compact_local p
  haveI := countable p
  infer_instance

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
