import ConjectureE.Hensel.HenselPoints
import ConjectureE.EtaleScheme.SchemeSections

/-! # The fundamental group is transitive on every integral finite étale cover -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureE.EtaleScheme
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A Ω : Type} [Field Ω] [CommRing A] [Algebra A Ω]
    {η : Spec (.of Ω) ⟶ X}

theorem affine_transitive [IsDomain A] [IsAlgClosed Ω] (C : EtaleFibre.Cover A) [IsDomain C.B]
    (x y : EtaleFibre.Points C Ω) : ∃ g : EtaleFibre.Fundamental A Ω,
      EtaleFibre.onFibre C g x = y := by
  let L := AlgebraicClosure (FractionRing A)
  have hi : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
    exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective _ _)
  haveI : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  haveI : Algebra.IsAlgebraic A L :=
    Algebra.IsAlgebraic.trans A (FractionRing A) L
  obtain ⟨T⟩ := EtaleFibre.path_exists (E := Ω) hi
  let e := (EtaleFibre.pathOfIso T).transport C
  obtain ⟨g,hg⟩ := EtaleFibre.generic_transitive hi C (e.symm x) (e.symm y)
  refine ⟨Aut.autMulEquivOfIso T g,?_⟩
  change e (EtaleFibre.onFibre C g (e.symm x)) = y
  rw [hg,Equiv.apply_symm_apply]

theorem transitive_at_chart [IsDomain A] [IsAlgClosed Ω] [PreconnectedSpace X]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (h : spec (algebraMap A Ω) ≫ j = η)
    (C : Cover X) [IsIntegral C.X] (x y : Points C η) :
    ∃ g : Fundamental η, onFibre C g x = y := by
  haveI := domain_model C j
  let e := C.pointEquiv j h
  obtain ⟨g,hg⟩ := affine_transitive (C.model j) (e.symm x) (e.symm y)
  refine ⟨pathFromChart j h h (EtaleFibre.pathOfIso g),?_⟩
  change e (EtaleFibre.onFibre (C.model j) g (e.symm x)) = y
  rw [hg,Equiv.apply_symm_apply]

theorem transitive [IsIntegral X] [IsAlgClosed Ω] (C : Cover X) [IsIntegral C.X]
    (x y : Points C η) : ∃ g : Fundamental η, onFibre C g x = y := by
  obtain ⟨B,j,hj,b,hb⟩ := Scheme.exists_Spec_apply_eq (η (IsLocalRing.closedPoint Ω))
  haveI : Nonempty (Spec B) := ⟨b⟩
  haveI : IsDomain B := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  have hr : Set.range η ⊆ Set.range j := by
    rintro _ ⟨w,rfl⟩
    exact ⟨b,hb.trans (congrArg η (Subsingleton.elim _ _))⟩
  letI : Algebra B Ω := (Spec.preimage (IsOpenImmersion.lift j η hr)).hom.toAlgebra
  apply transitive_at_chart (A := B) j _ C x y
  change Spec.map (Spec.preimage _) ≫ _ = _
  rw [Spec.map_preimage,IsOpenImmersion.lift_fac]

theorem Cover.onto [PreconnectedSpace X] (C : Cover X) [Nonempty C.X] : Surjective C.p := by
  have hc : IsClopen (Set.range C.p) :=
    ⟨C.p.isClosedMap.isClosed_range,C.p.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩

theorem Cover.nonempty [PreconnectedSpace X] [IsAlgClosed Ω] (C : Cover X) [Nonempty C.X]
    (η : Spec (.of Ω) ⟶ X) : Nonempty (Points C η) := by
  haveI := C.onto
  obtain ⟨a,ha⟩ := Hensel.geometric_lift C.p η
  exact ⟨a,ha⟩

end
end ConjectureE.EtaleScheme
