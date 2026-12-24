import ConjectureEGeometry.MarkedIncidenceClosure
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Finiteness of the marking closure above the symmetric quotient

The global pointing morphism is finite over the full symmetric quotient.
On any parameter model mapping to that quotient the open marking lifts into
this finite family. The ideals of the scheme-theoretic images give a closed
immersion of the marking closure into its image. The latter is proper with
finite fibres over the parameter, hence finite by Zariski's main theorem.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.AuxiliaryIncidence
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {A B P S : Scheme.{u}} (g : A ⟶ P) (r : P ⟶ S)
    [IsSeparated r] [LocallyOfFiniteType r] [IsFinite (g ≫ r)]

/-- The scheme-theoretic image of a family finite over S is finite over S
inside any separated locally finite-type ambient S-scheme. -/
theorem finite_imageParameter : IsFinite (g.imageι ≫ r) := by
  haveI : IsProper g := IsProper.of_comp g r
  haveI : IsProper (g.imageι ≫ r) := by
    suffices UniversallyClosed (g.imageι ≫ r) from ⟨⟩
    haveI : UniversallyClosed (g.toImage ≫ g.imageι ≫ r) := by
      rw [Scheme.Hom.toImage_imageι_assoc]; infer_instance
    exact .of_comp_surjective g.toImage _
  haveI : LocallyQuasiFinite (g.imageι ≫ r) := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro s
    apply (((g ≫ r).finite_preimage_singleton s).image g.toImage).subset
    intro x hx
    obtain ⟨a,rfl⟩ := g.toImage.surjective x
    refine ⟨a,?_,rfl⟩
    change (g ≫ r) a = s
    change (g.toImage ≫ g.imageι ≫ r) a = s at hx
    simpa only [Scheme.Hom.toImage_imageι_assoc] using hx
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- A factorization of a marked open through the finite family gives
containment of the corresponding *ideals*, hence a closed immersion of
their schematic images. -/
theorem image_containment (g : A ⟶ P) (d : B ⟶ P) (m : B ⟶ A) (factor : m ≫ g = d) :
    ∃ c : d.image ⟶ g.image, IsClosedImmersion c ∧ c ≫ g.imageι = d.imageι := by
  have h : g.ker ≤ d.ker := factor ▸ m.le_ker_comp g
  let c := Scheme.IdealSheafData.inclusion h
  have hc : c ≫ g.imageι = d.imageι := Scheme.IdealSheafData.inclusion_subschemeι h
  haveI : IsClosedImmersion (c ≫ g.imageι) := hc ▸ inferInstanceAs (IsClosedImmersion d.imageι)
  exact ⟨c,IsClosedImmersion.of_comp_isClosedImmersion c g.imageι,hc⟩

theorem finite_subimage_parameter (d : B ⟶ P) (m : B ⟶ A) (factor : m ≫ g = d) :
    IsFinite (d.imageι ≫ r) := by
  obtain ⟨c,hc,eq⟩ := image_containment g d m factor
  letI := hc
  letI := finite_imageParameter g r
  rw [← eq, Category.assoc]
  infer_instance

end
end ConjectureEGeometry.AuxiliaryIncidence

namespace ConjectureEGeometry.ProjectiveQuotient
open SymmetricPowerCharts AuxiliaryIncidence
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k σ : Type} [Field k] {X V Y : Scheme} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p]
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {m : ℕ} (j : Fin m)
local notation "π" => projection p (i := i) j
local notation "W" => globalConfiguration p (i := i) (Fin m)
variable (s : Y ⟶ Spec (.of k)) (u : (globalConfiguration p (i := i) (Fin m)).toScheme ⟶ Y)
    (hu : u ≫ s = configurationStructure p (i := i) (Fin m))
    (ρ : Y ⟶ globalQuotient p (i := i) (Set.univ : Set (Equiv.Perm (Fin m))))
    (hρ : ρ ≫ quotientStructure p (i := i) (Set.univ : Set (Equiv.Perm (Fin m))) = s)
    (agree : u ≫ ρ = (globalConfiguration p (i := i) (Fin m)).ι)
local notation "Y₁" => pullback π ρ
local notation "mark" => graphInChart p j s u hu ≫ productMap s p u

/-- Pull the full global marked family back to the model and map it into
Y × X by its parameter and evaluation. -/
def symmetricGraphOver : (Y₁) ⟶ pullback s p :=
  pullback.lift (pullback.snd π ρ) (pullback.fst π ρ ≫ evaluation p j) (by
    rw [← hρ, ← pullback.condition_assoc, Category.assoc, evaluation_over, forgetGlobal_over])

include agree in
omit [LocallyOfFiniteType p] [IsSeparated p] in
/-- The marked open factors through the actual finite family, before taking
any scheme-theoretic image. -/
theorem markedOpen_factors :
    ∃ a : (π ⁻¹ᵁ W).toScheme ⟶ Y₁, a ≫ symmetricGraphOver p j s ρ hρ = mark := by
  let a : (π ⁻¹ᵁ W).toScheme ⟶ Y₁ := pullback.lift (f := π) (g := ρ) (π ⁻¹ᵁ W).ι ((π ∣_ W) ≫ u) (by rw [Category.assoc,agree,morphismRestrict_ι])
  refine ⟨a,?_⟩
  apply pullback.hom_ext
  · simp only [symmetricGraphOver, Category.assoc, pullback.lift_fst, a, pullback.lift_snd,
      productMap_fst, graphInChart_parameter_assoc]
  · simp only [symmetricGraphOver, Category.assoc, pullback.lift_snd, a, pullback.lift_fst_assoc,
      productMap_snd, graphInChart_evaluation, configurationEvaluation]

include hρ agree in
/-- The marking closure on any model resolving the symmetric quotient is
finite, including above collisions and other boundary points. -/
theorem markedClosure_finite : IsFinite (closureParameter s p u (graphInChart p j s u hu)) := by
  letI : IsFinite (π) := forgetGlobal_finite p (i := i) (Set.subset_univ (stabilizer j))
  let H := symmetricGraphOver p j s ρ hρ
  haveI : IsFinite (H ≫ pullback.fst s p) := by
    rw [show H ≫ pullback.fst s p = pullback.snd π ρ from pullback.lift_fst ..]
    exact MorphismProperty.pullback_snd _ _ inferInstance
  obtain ⟨a,ha⟩ := markedOpen_factors p j s u hu ρ hρ agree
  exact finite_subimage_parameter H (pullback.fst s p) (mark) a ha

end
end ConjectureEGeometry.ProjectiveQuotient
