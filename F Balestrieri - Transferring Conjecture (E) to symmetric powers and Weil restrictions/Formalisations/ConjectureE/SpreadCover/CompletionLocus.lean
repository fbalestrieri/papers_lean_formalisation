import ConjectureE.SpreadCover.GenericLocalizations

/-! # The étale locus of a finite completion -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.SpreadCover
open CurveMap Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {T X Y S : Scheme.{0}} {A B : CommRingCat.{0}}

/-- The open subset where the map is étale. -/
def locus (f : X ⟶ Y) : Set X :=
  {x | ∃ (V : Scheme.{0}) (j : V ⟶ X), IsOpenImmersion j ∧ Etale (j ≫ f) ∧ x ∈ Set.range j}

theorem locus_open (f : X ⟶ Y) : IsOpen (locus f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨V,j,hj,he,hx⟩
  exact ⟨_,fun y hy => ⟨V,j,hj,he,hy⟩,j.isOpenMap.isOpen_range,hx⟩

theorem etale_on (f : X ⟶ Y) (a : T ⟶ X) [IsOpenImmersion a]
    (ha : Set.range a ⊆ locus f) : Etale (a ≫ f) := by
  choose V j hj he hx using fun t : T => ha (Set.mem_range_self t)
  let C : T.OpenCover := {
    I₀ := T
    X t := pullback a (j t)
    f t := pullback.fst a (j t)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_,fun t => inferInstanceAs (IsOpenImmersion (pullback.fst a (j t)))⟩
      intro t
      refine ⟨t,?_⟩
      change t ∈ Set.range (pullback.fst a (j t))
      rw [IsOpenImmersion.range_pullbackFst]
      exact hx t }
  apply IsZariskiLocalAtSource.of_openCover (P := @Etale) C
  intro t
  change Etale (pullback.fst a (j t) ≫ a ≫ f)
  rw [← Category.assoc,pullback.condition,Category.assoc]
  infer_instance

theorem locus_spec (f : A ⟶ B) [IsNoetherianRing A] (hf : f.hom.Finite)
    (x : PrimeSpectrum B) (h : letI := f.hom.toAlgebra; Algebra.IsEtaleAt A x.asIdeal) :
    x ∈ locus (Spec.map f) := by
  letI := f.hom.toAlgebra
  haveI : Module.Finite A B := RingHom.finite_algebraMap.mp hf
  haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.IsEtaleAt A x.asIdeal := h
  obtain ⟨b,hb,he⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) x.asIdeal
  let Z := Localization.Away b
  let j := spec (algebraMap B Z)
  refine ⟨_,j,inferInstance,?_,?_⟩
  · have eq : j ≫ Spec.map f = spec (algebraMap A Z) := by rw [spec,← Spec.map_comp]; rfl
    rw [eq]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr he)
  · change x ∈ Set.range (PrimeSpectrum.comap (algebraMap B Z))
    rw [PrimeSpectrum.localization_away_comap_range Z b]
    exact hb

theorem locus_comp {f : X ⟶ Y} {a : S ⟶ T} (i : S ⟶ X) (j : T ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] (e : i ≫ f = a ≫ j)
    {x : S} (h : x ∈ locus a) : i x ∈ locus f := by
  obtain ⟨V,u,hu,he,z,rfl⟩ := h
  refine ⟨V,u ≫ i,inferInstance,?_,z,rfl⟩
  rw [Category.assoc,e,← Category.assoc]
  infer_instance

end
end ConjectureE.SpreadCover
