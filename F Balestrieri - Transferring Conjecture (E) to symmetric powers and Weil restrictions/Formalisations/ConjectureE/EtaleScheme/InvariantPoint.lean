import ConjectureE.EtaleScheme.SchemeFibre
import ConjectureE.EtaleFibre.InvariantSpecialization

/-! # Closed points invariant under all automorphisms of a finite étale cover -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.EtaleScheme
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {U : Scheme.{0}} {A : Type} [CommRing A]

theorem invariant_open [PreconnectedSpace U] [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (C : Cover U) [IsIntegral C.X] (j : Spec (.of A) ⟶ U) [IsOpenImmersion j] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (x : Spec (.of E) ⟶ C.X),
      Mono x ∧ ∀ g : C.X ⟶ C.X, g ≫ C.p = C.p →
        ∃ σ : Gal(E/ℚ), spec σ.toAlgHom.toRingHom ≫ x = x ≫ g := by
  let B := (C.model j).B
  haveI : IsDomain B := domain_model C j
  have hi : Function.Injective (algebraMap A B) :=
    Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance
  obtain ⟨E,hE,nE,z,hz,t⟩ := EtaleFibre.invariant_specialization (algebraMap A B) hi
    (RingHom.finite_algebraMap.mpr inferInstance)
  haveI : IsClosedImmersion (spec z) := IsClosedImmersion.spec_of_surjective _ hz
  haveI : IsOpenImmersion (C.inc j) :=
    MorphismProperty.of_isPullback (C.cartesian j).flip inferInstance
  refine ⟨E,hE,nE,spec z ≫ C.inc j,inferInstance,fun g hg => ?_⟩
  let sq := C.cartesian j
  have he : (C.inc j ≫ g) ≫ C.p = spec (algebraMap A B) ≫ j := by
    rw [Category.assoc,hg]
    exact sq.w
  let w := sq.lift _ _ he
  obtain ⟨f,hf⟩ := affine_map w (sq.lift_snd _ _ _)
  obtain ⟨σ,hσ⟩ := t f.toRingHom f.comp_algebraMap
  have eq : spec σ.toAlgHom.toRingHom ≫ spec z = spec z ≫ w := by
    rw [← hf,spec_comp,spec_comp]
    exact congrArg spec (RingHom.ext hσ)
  refine ⟨σ,?_⟩
  rw [← Category.assoc,eq,Category.assoc,Category.assoc]
  exact congrArg (spec z ≫ ·) (sq.lift_fst _ _ _)

/-- Hilbert irreducibility in a form requiring no rational points on
the base. The point upstairs is a monomorphism and every automorphism
of the cover induces a unique automorphism on its residue field. -/
theorem invariant_point [IsIntegral U] (p : U ⟶ Spec (.of ℚ)) [LocallyOfFiniteType p]
    (C : Cover U) [IsIntegral C.X] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (x : Spec (.of E) ⟶ C.X),
      Mono x ∧ ∀ g : C.X ⟶ C.X, g ≫ C.p = C.p →
        ∃ σ : Gal(E/ℚ), spec σ.toAlgHom.toRingHom ≫ x = x ≫ g := by
  obtain ⟨u⟩ : Nonempty U := inferInstance
  obtain ⟨A,j,hj,⟨a,_⟩,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show u ∈ (⊤ : U.Opens) from trivial)
  haveI : Nonempty (Spec A) := ⟨a⟩
  haveI : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  let f := Spec.preimage (j ≫ p)
  letI : Algebra ℚ A := f.hom.toAlgebra
  haveI : Algebra.FiniteType ℚ A := by
    apply RingHom.finiteType_algebraMap.mp
    change f.hom.FiniteType
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),show Spec.map f = j ≫ p from Spec.map_preimage _]
    infer_instance
  exact invariant_open C j

end
end ConjectureE.EtaleScheme
