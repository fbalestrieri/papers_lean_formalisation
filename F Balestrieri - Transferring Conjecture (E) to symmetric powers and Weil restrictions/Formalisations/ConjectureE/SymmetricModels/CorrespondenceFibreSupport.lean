import ConjectureE.SymmetricModels.IncidenceComparison

/-! # Reduced support of a finite étale fibre -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.GeometricModels
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.CorrespondenceCycles
open Infinitesimal SheafLift NumberField
open ZeroCycle Adelic Brauer Lifting
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open ConjectureEGeometry
attribute [local instance] Ideal.Quotient.field

theorem reduced_embedded_cycle (K : Type) [Field K]
    (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A] [_root_.IsReduced A]
    (j : space A ⟶ X) [IsClosedImmersion j] :
    ∃ Z : Finset (ClosedPoint X), PrincipalDegree.fibreCycle K A j = reduced Z := by
  classical
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let z (x : MaximalSpectrum A) := ZeroCycles.imagePoint (PrincipalDegree.residueImmersion A j x)
    (ZeroCycles.Localization.fieldPoint (PrincipalDegree.Residue A x))
  have hz (x : MaximalSpectrum A) : (z x).val = j x.toPrimeSpectrum := by
    change j (PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal)
      (ZeroCycles.Localization.fieldPoint (AffineSymmetricPower.Residue x)).val) = _
    rw [AffineSymmetricPower.residuePoint_on_chart]
  have hin : Function.Injective z := by
    intro x y he
    have e := congrArg Subtype.val he
    rw [hz,hz] at e
    exact MaximalSpectrum.toPrimeSpectrum_injective (j.isClosedEmbedding.injective e)
  refine ⟨(PrincipalDegree.points K A).image z,?_⟩
  rw [PrincipalDegree.fibreCycle,reduced,Finset.sum_image hin.injOn]
  simp_rw [AffineSymmetricPower.localMultiplicity_one,one_nsmul]
  rfl

variable {σ : Type} {p : X ⟶ space k} [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {m : ℕ} (l : Fin m) [Algebra k K]
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "C₀" => configurationStructure p (i := i) (Fin m)
local notation "π₀" => ProjectiveQuotient.projection p (i := i) l
local notation "m₀" => markedConfigurationMap p (i := i) l
local notation "e₀" => configurationEvaluation p (i := i) l

theorem fibre_immersion (y : space K ⟶ (W).toScheme) (hy : y ≫ C₀ = toBase k K)
    [Algebra K A] (u : space A ⟶ (π₀ ⁻¹ᵁ W).toScheme)
    (sq : IsPullback u (toBase K A) (m₀) y) :
    ∃ j : space A ⟶ extended K p, IsClosedImmersion j ∧
      j ≫ structureMap K p = toBase K A ∧ j ≫ ZeroCycle.projection K p = u ≫ e₀ := by
  let a := ZeroCycle.projection K p
  let b := structureMap K p
  let h : IsPullback a b p (y ≫ C₀) := by
    rw [hy]
    exact .of_hasPullback _ _
  let g := configurationGraph p (i := i) l
  let t := pullback.lift (b ≫ y) a (by rw [Category.assoc,h.w]) (f := C₀) (g := p)
  let c := pullback.fst (C₀) p
  have ht : IsPullback t b c y := by
    have H := h.flip
    have e : IsPullback b (t ≫ pullback.snd (C₀) p) (y ≫ C₀) p := by
      rw [show t ≫ pullback.snd _ _ = a from pullback.lift_snd _ _ _]
      exact H
    exact (e.of_bot (pullback.lift_fst _ _ _).symm (.of_hasPullback (C₀) p)).flip
  have eq : (u ≫ e₀) ≫ p = toBase K A ≫ y ≫ C₀ := by
    rw [Category.assoc,configurationEvaluation_over,← Category.assoc]
    exact (congrArg (· ≫ C₀) sq.w).trans (Category.assoc _ _ _)
  let j := h.lift (u ≫ e₀) (toBase K A) eq
  have hj : j ≫ a = u ≫ e₀ := h.lift_fst _ _ _
  have hb : j ≫ b = toBase K A := h.lift_snd _ _ _
  have H : IsPullback u (j ≫ b) (g ≫ c) y := by
    rw [hb,show g ≫ c = m₀ from pullback.lift_fst _ _ _]
    exact sq
  have H' : IsPullback u j g t := by
    apply H.of_bot _ ht
    apply pullback.hom_ext
    · change _ ≫ c = _ ≫ c
      rw [Category.assoc,Category.assoc,show g ≫ c = m₀ from pullback.lift_fst _ _ _,
        ht.w,← Category.assoc,hb,sq.w]
    rw [Category.assoc,Category.assoc,show g ≫ pullback.snd _ _ = e₀ from pullback.lift_snd _ _ _,
      show t ≫ pullback.snd _ _ = a from pullback.lift_snd _ _ _,hj]
  exact ⟨j,MorphismProperty.of_isPullback H' (configurationGraph_closed p l),hb,hj⟩

/-- Every configuration point has a reduced cycle supported on its
actual marked fibre, with residue degrees summing to the number of labels. -/
theorem configuration_support (y : space K ⟶ (W).toScheme) (hy : y ≫ C₀ = toBase k K) :
    ∃ Z : Finset (ClosedPoint (extended K p)), degree (structureMap K p) (reduced Z) = m ∧
      Nonempty (MarkedCycleFibre p (i := i) K m l y Z) := by
  obtain ⟨hfin,het⟩ := globalConfiguration_finite_etale p (i := i) l
  let F : Disc.FiniteChart (m₀) y := Disc.FiniteChart.ofFinite _ _
  letI : Algebra K F.ring := F.algebra
  letI : Module.Finite K F.ring := F.finite
  have H : Etale (toBase K F.ring) := MorphismProperty.of_isPullback F.sq het
  haveI : Algebra.Etale K F.ring :=
    RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff (P := @Etale) |>.mp H)
  haveI : _root_.IsReduced F.ring := Algebra.FormallyUnramified.isReduced_of_field K _
  obtain ⟨j,hj,hb,he⟩ := fibre_immersion (A := F.ring) l y hy F.lift F.sq
  obtain ⟨Z,hZ⟩ := reduced_embedded_cycle K F.ring j
  have h := F.sq.flip.paste_vert (isPullback_morphismRestrict (π₀) W)
  refine ⟨Z,?_,⟨{ ring := F.ring
                  immersion := j
                  fibreIso := h.isoPullback.symm
                  field_projection := h.isoPullback_hom_fst
                  immersion_over := hb
                  evaluation := ?_
                  cycle_eq := hZ }⟩⟩
  · rw [← hZ,degree_eq_degree,PrincipalDegree.degree_fibreCycle _ _ _ _ hb,
      Disc.FiniteChart.field_rank (A := F.ring) F.sq]
    exact congrArg Nat.cast ((globalConfiguration_finrank p l _).trans (Fintype.card_fin m))
  · rw [Iso.symm_inv,← Category.assoc,h.isoPullback_hom_snd,Category.assoc]
    exact he

end
end ConjectureE.GeometricModels
