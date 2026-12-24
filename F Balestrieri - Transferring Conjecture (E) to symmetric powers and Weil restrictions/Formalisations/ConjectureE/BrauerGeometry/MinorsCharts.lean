import Hironaka.Scheme.BlowUp.Glue.GlobalCharts
import ConjectureE.BrauerGeometry.MinorsComparison

/-! # Affine charts on the blow-up of the ideal of minors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

open Scheme.IdealSheafData

theorem on_chart (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    (r : Z ⟶ I.blowUp) {T : Z.Opens} (hT : IsAffineOpen T)
    (ht : T ≤ r ⁻¹ᵁ (blowUp.chart I U a).opensRange) :
    ∃ h : T ≤ (r ≫ I.blowUpπ) ⁻¹ᵁ U.1,
      (I.ideal U).map ((r ≫ I.blowUpπ).appLE _ T h).hom =
        Ideal.span {((r ≫ I.blowUpπ).appLE _ T h).hom a.1} := by
  let c := blowUp.chart I U a
  let t := IsOpenImmersion.lift c (hT.fromSpec ≫ r) (by
    rintro _ ⟨x,rfl⟩
    exact ht (show hT.fromSpec x ∈ T by rw [← SetLike.mem_coe,← hT.range_fromSpec]; exact ⟨x,rfl⟩))
  let e := Spec.preimage t
  let f := CommRingCat.ofHom (algebraMap Γ(X,U) (affineBlowUpAlgebra (I.ideal U) a.1))
  have hi : T ≤ (r ≫ I.blowUpπ) ⁻¹ᵁ U.1 :=
    fun _ hx => blowUp.range_chart_subset I U a (ht hx)
  have he : (r ≫ I.blowUpπ).appLE _ T hi = f ≫ e := by
    apply Spec.map_injective
    apply (cancel_mono (affineOpens_isAffineOpen U).fromSpec).mp
    rw [IsAffineOpen.SpecMap_appLE_fromSpec _ _ hT,Spec.map_comp,
      show Spec.map e = t from Spec.map_preimage t, Category.assoc]
    have hc : c ≫ I.blowUpπ = Spec.map f ≫ (affineOpens_isAffineOpen U).fromSpec :=
      blowUp.chart_π I U a
    rw [← hc,← Category.assoc t, show t ≫ c = hT.fromSpec ≫ r from IsOpenImmersion.lift_fac ..,
      Category.assoc]
  refine ⟨hi,?_⟩
  rw [he,CommRingCat.hom_comp,← Ideal.map_map]
  have H : (I.ideal U).map f.hom = Ideal.span {f.hom a.1} :=
    affineBlowUpAlgebra.map_algebraMap_eq_span_singleton a.2
  rw [H,Ideal.map_span,Set.image_singleton,RingHom.comp_apply]

theorem chart_ne (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    {x : I.blowUp} (hx : x ∈ Set.range (blowUp.chart I U a)) : a.1 ≠ 0 := by
  obtain ⟨v,-⟩ := hx
  haveI : Nontrivial (affineBlowUpAlgebra (I.ideal U) a.1) := PrimeSpectrum.nontrivial v
  have hn := nonZeroDivisors.ne_zero
    (affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := I.ideal U) (a := a.1))
  exact fun eq => hn (by rw [eq,map_zero])

theorem charts (p : Y ⟶ X) [IsFinite p] [IsLocallyNoetherian X]
    (r : Z ⟶ (sheaf p m).blowUp) (x : Z) :
    ∃ (T : Z.Opens) (U : X.Opens),
      x ∈ T ∧ IsAffineOpen T ∧ IsAffineOpen U ∧
      ∃ ht : T ≤ (r ≫ (sheaf p m).blowUpπ) ⁻¹ᵁ U,
        letI := (p.app U).hom.toAlgebra
        ∃ (v : Fin m → Γ(Y,p ⁻¹ᵁ U)) (l : Fin m → Γ(Y,p ⁻¹ᵁ U) →ₗ[Γ(X,U)] Γ(X,U)),
          (pairing v l).det ≠ 0 ∧
          (ideal (p.app U) m).map ((r ≫ (sheaf p m).blowUpπ).appLE U T ht).hom ≤
            Ideal.span {((r ≫ (sheaf p m).blowUpπ).appLE U T ht).hom (pairing v l).det} := by
  let I := sheaf p m
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.blowUpπ (r x))) isOpen_univ
  let A : X.affineOpens := ⟨U,hU⟩
  letI := (p.app U).hom.toAlgebra
  let s : Set (I.ideal A) := {a | ∃ (v : Fin m → Γ(Y,p ⁻¹ᵁ U))
    (l : Fin m → Γ(Y,p ⁻¹ᵁ U) →ₗ[Γ(X,U)] Γ(X,U)), a.1 = (pairing v l).det}
  have hs : Ideal.span (Subtype.val '' s) = I.ideal A := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨a,-,rfl⟩
      exact a.2
    · rintro _ ⟨v,l,rfl⟩
      exact Ideal.subset_span ⟨⟨_,det_mem v l⟩,⟨v,l,rfl⟩,rfl⟩
  have H : r x ∈ (I.blowUpπ ⁻¹ᵁ A.1 : Set I.blowUp) := hx
  rw [← blowUp.iUnion_range_chart_of_span_eq I A s hs] at H
  obtain ⟨a,hsa,ha⟩ := Set.mem_iUnion₂.mp H
  let O := r ⁻¹ᵁ (blowUp.chart I A a).opensRange
  obtain ⟨_,⟨T,hT,rfl⟩,hxT,sub⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ O from ha) O.isOpen
  obtain ⟨ht,he⟩ := on_chart I A a r hT sub
  obtain ⟨v,l,eq⟩ := hsa
  refine ⟨T,U,hxT,hT,hU,ht,v,l,?_,?_⟩
  · rw [← eq]
    exact chart_ne I A a ha
  · rw [← eq]
    exact he.le

end
end ConjectureE.BrauerGeometry.Minors
