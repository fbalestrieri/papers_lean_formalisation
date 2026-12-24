import ConjectureE.Gabber.LocalRingMaps
import ConjectureE.GeometricCohomology.FixedSection
import ConjectureE.GeometricCohomology.Jets.PathConnected
import Mathlib.Topology.Baire.LocallyCompactRegular
import ConjectureE.GeometricCohomology.DivisorShrink

/-! # Very general points on smooth complex schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1120000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}

open SmoothDimension Monic.Parameters
open SheafLift SheafLift.Purity SheafLift.RootTrace ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles TopologicalSpace

namespace Jet

open EtaleScheme

variable {r m : ℕ} {D E F U W : Scheme.{0}} {p : X ⟶ Spec (.of ℚ)} {j : X ⟶ Proj (projGrading ℚ n)}

open ConjectureEGeometry ComplexPoints AuxiliaryTopology Analytification
open Topology
namespace VeryGeneral

variable {ι : Type} [Countable ι]

/-- Simultaneous avoidance of a countable family of proper principal
closed sets in a smooth integral complex affine variety. -/
theorem affine [Algebra ℂ A] [IsDomain A]
    [Algebra.IsStandardSmoothOfRelativeDimension m ℂ A]
    (e : A →ₐ[ℂ] ℂ) (g : ι → A) (hg : ∀ i, g i ≠ 0) :
    ∃ z : A →ₐ[ℂ] ℂ, ∀ i, z (g i) ≠ 0 := by
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  obtain ⟨C⟩ := frame_chart F e
  haveI := C.map.open_source.baireSpace
  haveI := C.map.toHomeomorphSourceTarget.baireSpace
  haveI : Nonempty C.map.target := ⟨⟨_,C.map.map_source C.mem⟩⟩
  let V : ι → Set C.map.target := fun i =>
    Subtype.val ⁻¹' {z : A →ₐ[ℂ] ℂ | z (g i) ≠ 0}
  have ho : ∀ i, IsOpen (V i) := fun i =>
    (isOpen_ne_fun (eval_continuous (g i)) continuous_const).preimage continuous_subtype_val
  have hd : ∀ i, Dense (V i) := fun i =>
    (Connected.dense_principal (m := m) (hg i)).preimage C.map.open_target.isOpenMap_subtype_val
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨z.val,Set.mem_iInter.mp hz⟩

theorem principal_subopen {i : Spec (.of A) ⟶ X} [IsOpenImmersion i]
    [IrreducibleSpace X] [Nonempty (Spec (.of A))]
    (V : Set X) (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ a : A, a ≠ 0 ∧ Set.range (principal a) ⊆ i ⁻¹' V := by
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := nonempty_preirreducible_inter i.isOpenEmbedding.isOpen_range
    ho (Set.range_nonempty i) hne
  obtain ⟨a,ha,ha'⟩ := basic_near (ho.preimage i.continuous) (show x ∈ i ⁻¹' V from hx)
  exact ⟨a,fun e => ha (e ▸ x.asIdeal.zero_mem),ha'⟩

/-- A complex point in countably many nonempty Zariski opens. -/
theorem simultaneous (p : X ⟶ Spec CField) [AlgebraicGeometry.IsIntegral X]
    [Smooth p] (V : ι → Set X) (ho : ∀ i, IsOpen (V i)) (hne : ∀ i, (V i).Nonempty) :
    ∃ z : Pt p, ∀ i, Analytification.support z ∈ V i := by
  obtain ⟨x,hx,_⟩ := point_in p isOpen_univ.isLocallyClosed Set.univ_nonempty
  let a : Pt p := ⟨x,hx⟩
  obtain ⟨m,hm⟩ := global_dimension p
  obtain ⟨A,i,f,hi,ha,hf,hf'⟩ := standard_chart (n := m) p (Analytification.support a)
  letI : Algebra ℂ A := f.toAlgebra
  haveI := hf'.toAlgebra
  haveI : Nonempty (Spec A) := ⟨ha.choose⟩
  haveI := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion i)
  have he : i ≫ p = sp (algebraMap ℂ A) := hf
  obtain ⟨e,_⟩ := point_morphism i he a ha
  choose g hg hg' using fun l => principal_subopen (i := i) (V l) (ho l) (hne l)
  obtain ⟨z,hz⟩ := affine (m := m) e g hg
  refine ⟨Analytification.point i he z,fun l => hg' l ((principal_range (g l) _).mpr ?_)⟩
  change z (g l) ∉ (IsLocalRing.closedPoint ℂ).asIdeal
  rw [Subsingleton.elim (IsLocalRing.closedPoint ℂ) (⊥ : PrimeSpectrum ℂ)]
  exact hz l

end VeryGeneral

end Jet

end
end ConjectureE.GeometricCohomology
