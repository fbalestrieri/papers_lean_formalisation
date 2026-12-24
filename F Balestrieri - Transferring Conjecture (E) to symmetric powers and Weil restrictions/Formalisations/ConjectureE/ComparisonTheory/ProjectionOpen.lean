import ConjectureE.ComparisonTheory.ProjectionTest
import ConjectureE.SpreadCover.CompletionLocus

/-! # Analytic and scheme-theoretic properties of finite projections -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open Hypersurface SpreadCover Topology TopologicalSpace
namespace Projection
variable {A : Type} [CommRing A] [Algebra ℂ A]
local notation "SpecOf" A:arg => Spec (CommRingCat.of A)

theorem contractible (n : ℕ) : ContractibleSpace (Pt (sp (algebraMap ℂ (Polys n)))) := by
  let p := sp (algebraMap ℂ (Polys n))
  let a := point (𝟙 _) (Category.id_comp p)
  have he : IsOpenEmbedding a := point_embedding _ _
  have hs : Function.Surjective a := fun x => point_morphism _ _ x ⟨support x,rfl⟩
  let e := (Equiv.ofBijective a ⟨he.injective,hs⟩).toHomeomorphOfContinuousOpen
    he.continuous he.isOpenMap
  exact ((evaluation n).trans e).symm.contractibleSpace

theorem finite_surjective [Nonempty X] [PreconnectedSpace Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] [IsFinite f] : Surjective f := by
  have hc : IsClopen (Set.range f) := ⟨f.isClosedMap.isClosed_range,f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩

theorem etale_above (f : X ⟶ Y) [IsFinite f] (x : X)
    (h : ∀ z, f z = f x → z ∈ locus f) :
    ∃ (V : Y.Opens) (_ : f x ∈ V), Etale (pullback.snd f V.ι) := by
  let V : Y.Opens := ⟨(f '' (locus f)ᶜ)ᶜ,
    (f.isClosedMap _ (locus_open f).isClosed_compl).isOpen_compl⟩
  have hx : f x ∈ V := fun ⟨y,hy,he⟩ => hy (h y he)
  let a := pullback.fst f V.ι
  let b := pullback.snd f V.ι
  haveI : Etale (a ≫ f) := by
    apply etale_on
    rintro _ ⟨z,rfl⟩
    by_contra e
    apply (b z).property
    exact ⟨a z,e,by rw [← Scheme.Hom.comp_apply,show a ≫ f = b ≫ V.ι from pullback.condition];rfl⟩
  haveI : Etale (b ≫ V.ι) := by rw [← show a ≫ f = b ≫ V.ι from pullback.condition];infer_instance
  exact ⟨V,hx,Etale.of_comp b V.ι⟩

theorem marked [Algebra.FiniteType ℂ A] (x : PrimeSpectrum A) (hx : IsClosed {x}) :
    ∃ e : A →ₐ[ℂ] ℂ, RingHom.ker e = x.asIdeal := by
  haveI := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  letI := Ideal.Quotient.field x.asIdeal
  haveI := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ x.asIdeal)
  let j : (A ⧸ x.asIdeal) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨j.comp (Ideal.Quotient.mkₐ ℂ x.asIdeal),?_⟩
  ext u
  rw [RingHom.mem_ker,AlgHom.comp_apply,map_eq_zero_iff j j.injective,
    Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]

end Projection

end
end ConjectureE.ComparisonTheory
