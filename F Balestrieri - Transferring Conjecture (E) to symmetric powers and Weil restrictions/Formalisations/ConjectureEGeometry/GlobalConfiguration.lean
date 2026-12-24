import ConjectureEGeometry.GlobalCycles
import ConjectureEGeometry.ConfigurationDegree

/-! # The configuration correspondence on a projective variety

The discriminant opens give a single open of the glued quotient. Forgetting a
mark there is finite étale of degree equal to the number of labels. The points
constructed from reduced cycles lie in this open.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem forgetGlobal_over {H G : Set (Equiv.Perm ι)} (incl : H ⊆ G) :
    forgetGlobal p (i := i) incl ≫ quotientStructure p G = quotientStructure p H := by
  apply colimit.hom_ext
  intro U
  rw [← Category.assoc, chart_forgetGlobal, Category.assoc, chart_structure, chart_structure]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (fixedInclusion (k := k) (A := sections p U) incl).comp_algebraMap)

instance unorderedChart_open (U : ProjectiveChart i) : IsOpenImmersion (unorderedChart p U ι) := by
  let e := (allFixedEquiv (k := k) (ι := ι) (sections p U)).toRingEquiv.toCommRingCatIso
  change IsOpenImmersion (Spec.map e.hom ≫ chartInclusion p Set.univ U)
  infer_instance

abbrev configurationChart (U : ProjectiveChart i) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (configurationOpen k (sections p U) ι).ι ≫ unorderedChart p U ι

def globalConfiguration (ι : Type) [Fintype ι] [DecidableEq ι] :
    (globalQuotient p (Set.univ : Set (Equiv.Perm ι)) (i := i)).Opens :=
  ⨆ U : ProjectiveChart i, (configurationChart p U ι).opensRange

private theorem configuration_square (U : ProjectiveChart i) (j : ι) :
    IsPullback (configurationProjection k (sections p U) ι j)
      ((markedProjection k (sections p U) ι j ⁻¹ᵁ configurationOpen k (sections p U) ι).ι ≫ chartInclusion p (stabilizer j) U)
      (configurationChart p U ι) (projection p j) :=
  (isPullback_morphismRestrict (markedProjection k (sections p U) ι j)
    (configurationOpen k (sections p U) ι)).paste_vert (unorderedChart_square p U j)

theorem globalConfiguration_finite_etale [LocallyOfFiniteType p] (j : ι) :
    IsFinite (projection p (i := i) j ∣_ globalConfiguration p ι) ∧
    Etale (projection p (i := i) j ∣_ globalConfiguration p ι) := by
  letI : IsFinite (projection p (i := i) j) := forgetGlobal_finite p _
  refine ⟨inferInstance, restrict_union _ (@Etale) _ fun U => ?_⟩
  let sq := (configuration_square p U j).flip
  have he := (configurationProjection_finite_etale k (sections p U) ι j).2
  rw [MorphismProperty.arrow_mk_iso_iff (@Etale)
    (morphismRestrictOpensRange (projection p j) (configurationChart p U ι))]
  rw [← sq.isoPullback_hom_snd] at he
  exact (MorphismProperty.cancel_left_of_respectsIso (@Etale) sq.isoPullback.hom _).mp he

theorem globalConfiguration_finrank [LocallyOfFiniteType p] (j : ι)
    (x : (globalConfiguration p ι (i := i)).toScheme) :
    (projection p j ∣_ globalConfiguration p ι).finrank x = Fintype.card ι := by
  let W := globalConfiguration p ι (i := i)
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  obtain ⟨s, hs⟩ := hU
  let u := configurationChart p U ι
  let t := IsOpenImmersion.lift W.ι u (by
    rw [Scheme.Opens.range_ι]
    exact (le_iSup (fun V : ProjectiveChart i => (configurationChart p V ι).opensRange) U :
      u.opensRange ≤ W))
  have ht : t ≫ W.ι = u := IsOpenImmersion.lift_fac _ _ _
  have hx : t s = x := Subtype.ext (by change (t ≫ W.ι) s = _; rw [ht]; exact hs)
  let sq := (configuration_square p U j).flip
  have big := sq
  change IsPullback _ _ _ u at big
  rw [← ht] at big
  have small := big.of_right' (isPullback_morphismRestrict (projection p j) W).flip
  obtain ⟨fin, et⟩ := globalConfiguration_finite_etale p (i := i) j
  letI := fin
  letI := et
  rw [← hx, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ small s]
  exact configurationProjection_finrank j s

theorem globalPointOfCycle_range_configuration [CharZero k] [LocallyOfFiniteType p]
    (K : Type u) [Field K] [CharZero K] [Algebra k K] (U : ProjectiveChart i)
    (z : Finset (MaximalSpectrum (BaseChange k K (sections p U)))) :
    Set.range (globalPointOfCycle p K U z) ⊆ (globalConfiguration p
      (Fin (cycleDegree (C := BaseChange k K (sections p U)) K z)) (i := i)).carrier := by
  rintro _ ⟨s, rfl⟩
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨U, configurationPointOfCycle K z s, ?_⟩
  change (configurationPointOfCycle K z ≫ (configurationOpen _ _ _).ι ≫ unorderedChart p U _) s = _
  rw [configurationPointOfCycle_over_assoc]
  rfl

end
end ConjectureEGeometry.ProjectiveQuotient
