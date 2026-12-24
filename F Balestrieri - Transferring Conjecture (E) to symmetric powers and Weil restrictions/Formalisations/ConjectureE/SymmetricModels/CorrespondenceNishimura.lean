import ConjectureE.BrauerGeometry.TraceRationalDomain

/-! # Lifting field points to a proper modification of a smooth projective variety -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.GeometricModels
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.CorrespondenceCycles
open Infinitesimal SheafLift NumberField
open ZeroCycle Hypersurface ProjectiveSpace
open ConjectureEGeometry ChowFiniteOrder PrincipalOrders PrincipalDegree
namespace Modification
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open RationalPoint (centre)
variable [CharZero k] (p : X ⟶ space k) (hp : Variety p)
    (f : Y ⟶ X) [IsProper f] (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]
    (s : U ⟶ Y) (hs : s ≫ f = j)

include hs hp in
theorem lift_section (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _) :
    ∃ z : space k ⟶ Y, z ≫ f = x := by
  haveI := hp.integral p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := hp.proper p
  obtain ⟨m,hm⟩ := SmoothDimension.global_dimension p
  by_cases hm' : m = 0
  · subst m
    haveI := LocallyOfFiniteType.isLocallyNoetherian p
    haveI := IsLocallyArtinian.of_topologicalKrullDim_le_zero (X := X) (by
      rw [SmoothDimension.field_dimension (n := 0) p]; simp)
    haveI : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
    have hj : Set.range x ⊆ Set.range j := fun y _ => Function.surjective_to_subsingleton j y
    exact ⟨IsOpenImmersion.lift j x hj ≫ s, by rw [Category.assoc,hs,IsOpenImmersion.lift_fac]⟩
  haveI : SmoothOfRelativeDimension (1+(m-1)) p := by
    rw [show 1+(m-1) = m by omega]; exact hm
  obtain ⟨_,i,_,he⟩ := hp.projective
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨t,ht,htc⟩ := nonempty_inter_closedPoints (Set.range_nonempty j)
    j.isOpenEmbedding.isOpen_range.isLocallyClosed
  let w : RationalPoint p := ⟨x,hx⟩
  let M : Set X := {t,centre w}
  have hc : ∀ a ∈ M, IsClosed {a} := by
    rintro a (rfl | ha)
    · exact htc
    rw [Set.mem_singleton_iff.mp ha]
    exact closed_centre w
  have ht' : t ∈ M := Set.mem_insert _ _
  have hmM : M.Finite := (Set.finite_singleton _).insert _
  obtain ⟨D,a,_,sub,_,_,_⟩ := complete_intersection he hmM hc ⟨_,ht'⟩ (m-1) 1 le_rfl
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (a ≫ p)
  haveI : AlgebraicGeometry.IsNoetherian D :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (a ≫ p)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (a ≫ p) }
  let C : Curve := ⟨D, by rw [SmoothDimension.field_dimension (n := 1) (a ≫ p)]; simp⟩
  obtain ⟨x',hx'⟩ := Disc.lift_field a x (sub (Set.mem_insert_of_mem _ (rfl : centre w = _)))
  obtain ⟨d,rfl⟩ := sub ht'
  have hg : Set.range (genericMorphism D ≫ a) ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    rw [Scheme.Hom.comp_apply,@Subsingleton.elim (PrimeSpectrum D.functionField) inferInstance b (IsLocalRing.closedPoint D.functionField)]
    change a (D.fromSpecStalk _ _) ∈ _
    rw [Scheme.fromSpecStalk_closedPoint]
    exact ((genericPoint_specializes d).map a.continuous).mem_open j.isOpenEmbedding.isOpen_range ht
  haveI : X.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from p]
    infer_instance
  haveI : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from f]
    infer_instance
  have hv : ∀ y : D, ValuationRing (D.presheaf.stalk y) := by
    apply normal_curve_stalk_valuation C
    intro z
    haveI := SmoothOfRelativeDimension.smooth 1 (a ≫ p)
    haveI := Projection.factorial_stalk (a ≫ p) z
    infer_instance
  obtain ⟨c,_,e⟩ := exists_extension_of_valuation_stalks a f
    (IsOpenImmersion.lift j _ hg ≫ s) (by rw [Category.assoc,hs,IsOpenImmersion.lift_fac]) hv
  exact ⟨x' ≫ c,by rw [Category.assoc,e,hx']⟩

include hs hp in
/-- The generic section of a proper modification of a smooth variety
suffices to lift points over all extension fields. -/
theorem lift_field (x : space L ⟶ X) : ∃ z : space L ⟶ Y, z ≫ f = x := by
  let c := x ≫ p
  letI : Algebra k L := (Spec.preimage c).hom.toAlgebra
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let a := pullback.fst p c
  let b := pullback.snd p c
  let y := pullback.lift x (𝟙 _) (show x ≫ p = 𝟙 _ ≫ c by rw [Category.id_comp])
  haveI : Surjective c := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Surjective a := MorphismProperty.pullback_fst _ _ ‹Surjective c›
  haveI : Surjective (pullback.fst j a) := MorphismProperty.pullback_fst _ _ ‹Surjective a›
  haveI : Nonempty ↥(pullback j a) := ⟨((pullback.fst j a).surjective (Classical.arbitrary U)).choose⟩
  let t := pullback.lift (pullback.fst j a ≫ s) (pullback.snd j a)
    (show (pullback.fst j a ≫ s) ≫ f = pullback.snd j a ≫ a by
      rw [Category.assoc,hs,pullback.condition])
  obtain ⟨z,hz⟩ := lift_section b (variety_extension p hp c) (pullback.snd f a)
    (pullback.snd j a) t (pullback.lift_snd _ _ _) y (pullback.lift_snd _ _ _)
  exact ⟨z ≫ pullback.fst f a,by rw [Category.assoc,pullback.condition,← Category.assoc,hz]; exact pullback.lift_fst _ _ _⟩

end
end Modification
end ConjectureE.GeometricModels
