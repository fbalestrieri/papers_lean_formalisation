import ConjectureE.GeometricCohomology.CountableOpens

/-! # Complex points mapping to the generic point of a countable model -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}

open GeometricCohomology.Jet GeometricCohomology.Jet.Analytification ConjectureEGeometry.ComplexPoints

theorem countable_model [IsAffine T] (q : T ⟶ space ℚ) [LocallyOfFiniteType q] :
    Countable Γ(T,⊤) := by
  let R := Γ(T,⊤)
  letI : Algebra ℚ R := (Spec.preimage (T.isoSpec.inv ≫ q)).hom.toAlgebra
  have he : spec (algebraMap ℚ R) = T.isoSpec.inv ≫ q := Spec.map_preimage _
  have hf : Algebra.FiniteType ℚ R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap ℚ R)) |>.mp
        (by rw [show Spec.map _ = T.isoSpec.inv ≫ q from he]; infer_instance))
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hf
  haveI : Countable (MvPolynomial (Fin n) ℚ) :=
    inferInstanceAs (Countable ((Fin n →₀ ℕ) →₀ ℚ))
  exact hf.countable

theorem generic_section [IsAffine T] [IsIntegral T] [IsIntegral B] (q : T ⟶ space ℚ)
    [LocallyOfFiniteType q] (p : B ⟶ space ℂ) [Smooth p] (i : B ⟶ T) [IsDominant i] :
    ∃ y : space ℂ ⟶ B, y ≫ p = 𝟙 _ ∧ IsDominant (y ≫ i) := by
  haveI := countable_model q
  obtain ⟨z,hz⟩ := T.isoSpec.inv.surjective (genericPoint T)
  obtain ⟨ι,_,V,ho,hV,hg⟩ := VeryGeneral.chart_opens T.isoSpec.inv z
  have hne (j : ι) : (i ⁻¹' V j).Nonempty := by
    obtain ⟨_,hx,x,rfl⟩ := (show Dense (Set.range i) from i.denseRange).inter_open_nonempty _ (ho j) ⟨_,hV j⟩
    exact ⟨x,hx⟩
  obtain ⟨y,hy⟩ := VeryGeneral.simultaneous p _ (fun j => (ho j).preimage i.continuous) hne
  refine ⟨morphism y,y.property.trans (Spec.map_id _),?_⟩
  have he : i (Analytification.support y) ⤳ genericPoint T := hz ▸ hg _ hy
  constructor
  intro t
  have hs : (morphism y ≫ i) (IsLocalRing.closedPoint ℂ) ⤳ t :=
    he.trans (genericPoint_specializes t)
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self (IsLocalRing.closedPoint ℂ)))
    (specializes_iff_mem_closure.mp hs)

end
end ConjectureE.ComparisonTheory.Curves
