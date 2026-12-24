import ConjectureEGeometry.WeilEtale
import ConjectureEGeometry.BrauerArtinFibreSection

/-! # A simultaneous étale neighborhood along a finite free map

If an affine étale covering of a finite free algebra is given, its Weil
restriction covers the base. The evaluation morphism supplies one section over
the entire inverse image of this new neighborhood, including nonreduced fibres.
-/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ConjectureEGeometry.WeilAffine
noncomputable section
universe u

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι k K)
  (A : Type u) [CommRing A] [Algebra K A] [Algebra.Etale K A] [Module.FaithfullyFlat K A]

theorem geometricPoint_affineRing (F : Type u) [Field F] [IsAlgClosed F] [Algebra k F] :
    Nonempty (affineRing b A →ₐ[k] F) := by
  let T := F ⊗[k] K
  letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
  haveI : Module.Finite F T := Module.Finite.of_basis (b.baseChange F)
  let t : (T ⊗[K] A) →ₐ[T] T :=
    (EtaleBrauer.finite_geometric_fibre_section F T (T ⊗[K] A)).some
  let s : A →ₐ[K] T := (t.restrictScalars K).comp Algebra.TensorProduct.includeRight
  exact ⟨(affinePoints b A).symm ((Algebra.TensorProduct.commRight k K F).symm.toAlgHom.comp s)⟩

theorem affineRing_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (algebraMap k (affineRing b A))) := by
  intro p
  let L := p.asIdeal.ResidueField
  let F := AlgebraicClosure L
  let a := (algebraMap L F).comp (algebraMap k L)
  letI : Algebra k F := a.toAlgebra
  let f := (geometricPoint_affineRing b A F).some
  refine ⟨⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap k _) (RingHom.ker f.toRingHom) = p.asIdeal
  rw [RingHom.comap_ker]
  calc
    _ = RingHom.ker (algebraMap k F) := congrArg RingHom.ker f.comp_algebraMap
    _ = _ := ?_
  change RingHom.ker ((algebraMap L F).comp (algebraMap k L)) = p.asIdeal
  rw [RingHom.ker_comp_of_injective _ (algebraMap L F).injective, Ideal.ker_algebraMap_residueField]

/-- The simultaneous neighborhood is a surjective étale covering of the affine base. -/
theorem affineRing_etaleTransversal :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap k (affineRing b A)))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap k (affineRing b A)))) :=
  ⟨(HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance),
   ⟨affineRing_comap_surjective b A⟩⟩

end
end ConjectureEGeometry.WeilAffine
