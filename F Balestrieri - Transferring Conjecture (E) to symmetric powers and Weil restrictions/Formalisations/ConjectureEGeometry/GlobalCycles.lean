import ConjectureEGeometry.GlobalIncidence
import ConjectureEGeometry.ConfigurationPoints

/-! # Rational configuration points on the glued scheme

A reduced effective cycle in a projective chart gives a point of the global
quotient. The base change of the global incidence to that point has exactly
the residue algebra of the cycle; its evaluation is induced by the marked
coordinate on the original projective variety.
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

theorem affineChart_over (U : ProjectiveChart i) :
    (chart_affine U).fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (sections p U))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) (chart_affine U) (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

variable (H : Set (Equiv.Perm ι))
def quotientStructure : globalQuotient p H (i := i) ⟶ Spec (.of k) :=
  colimit.desc (diagram p H) ⟨_, ⟨fun U => Spec.map (CommRingCat.ofHom (algebraMap k (fixedChart k (sections p U) H))), by
    intro U V f
    change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
    rw [← Spec.map_comp, Category.comp_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (fixedMap H (restriction p (leOfHom f))).comp_algebraMap)⟩⟩

@[reassoc] theorem chart_structure (U : ProjectiveChart i) :
    chartInclusion p H U ≫ quotientStructure p H =
      Spec.map (CommRingCat.ofHom (algebraMap k (fixedChart k (sections p U) H))) := colimit.ι_desc _ _

omit H in
theorem evaluation_over (j : ι) :
    evaluation p (i := i) j ≫ p = quotientStructure p (stabilizer j) := by
  apply colimit.hom_ext
  intro U
  rw [← Category.assoc, chart_evaluation, chart_structure]
  change (markedPointMap _ _ _ _ ≫ _) ≫ _ = _
  rw [Category.assoc, affineChart_over, markedPointMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (markedCoordinate k (sections p U) ι j).comp_algebraMap)

omit H in
def allFixedEquiv (A : Type u) [CommRing A] [Algebra k A] :
    fixedChart k A (Set.univ : Set (Equiv.Perm ι)) ≃ₐ[k] invariantRing k A ι :=
  Subalgebra.equivOfEq _ _ (by ext x; exact ⟨fun h s => h s (Set.mem_univ _), fun h s _ => h s⟩)

def unorderedChart (U : ProjectiveChart i) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Spec (.of (invariantRing k (sections p U) ι)) ⟶ globalQuotient p (Set.univ : Set (Equiv.Perm ι)) (i := i) :=
  Spec.map (CommRingCat.ofHom (allFixedEquiv (k := k) (ι := ι) (sections p U)).toRingEquiv.toRingHom) ≫ chartInclusion p _ U

abbrev projection (j : ι) := forgetGlobal p (i := i) (Set.subset_univ (stabilizer j))

theorem unorderedChart_square (U : ProjectiveChart i) (j : ι) :
    IsPullback (markedProjection k (sections p U) ι j) (chartInclusion p (stabilizer j) U)
      (unorderedChart p U ι) (projection p (i := i) j) := by
  let e := (allFixedEquiv (k := k) (ι := ι) (sections p U)).toRingEquiv.toCommRingCatIso
  let v := Spec.map e.hom
  have sm : IsPullback (markedProjection k (sections p U) ι j) (𝟙 _) v
      (forgetChart p (Set.subset_univ (stabilizer j)) U) := by
    apply IsPullback.of_vert_isIso
    constructor
    rw [Category.id_comp]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  simpa only [Category.id_comp] using sm.paste_vert (forget_chart_square p (Set.subset_univ (stabilizer j)) U)

variable [CharZero k] [LocallyOfFiniteType p] (K : Type u) [Field K] [CharZero K] [Algebra k K]
  (U : ProjectiveChart i) (z : Finset (MaximalSpectrum (BaseChange k K (sections p U))))
local notation "Rᵤ" => sections p U
local notation "J" => Fin (cycleDegree (C := BaseChange k K Rᵤ) K z)

def globalPointOfCycle : Spec (.of K) ⟶ globalQuotient p (Set.univ : Set (Equiv.Perm J)) (i := i) :=
  schemePointOfCycle K z ≫ unorderedChart p U J

omit [CharZero k] in
theorem globalPointOfCycle_over :
    globalPointOfCycle p K U z ≫ quotientStructure p _ = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  simp only [globalPointOfCycle, unorderedChart, Category.assoc, chart_structure]
  simp only [schemePointOfCycle, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  exact (pointOfCycle K z).commutes a

variable (j : Fin (cycleDegree (C := BaseChange k K (sections p U)) K z))
attribute [local instance] pointScalars markedAlgebra
local notation "F" => geometricFibre (k := k) (A := Rᵤ) (L := K) j

def globalFibreIso : pullback (globalPointOfCycle p K U z) (projection p (i := i) j) ≅ Spec (.of F) :=
  ((IsPullback.of_hasPullback (schemePointOfCycle K z) (markedProjection k Rᵤ J j)).paste_vert
    (unorderedChart_square p U j)).isoPullback.symm ≪≫ cycleFibrePullbackIso K z j

omit [CharZero k] in
/-- Evaluation of the global incidence on that fibre is the original
chart evaluation followed by the inclusion of the chart into X. -/
theorem globalFibreIso_evaluation :
    (globalFibreIso p K U z j).inv ≫ pullback.snd _ _ ≫ evaluation p j =
      cycleFibreImmersion K z j ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Rᵤ →ₐ[k] BaseChange k K Rᵤ).toRingHom) ≫ (chart_affine U).fromSpec := by
  dsimp only [globalFibreIso, globalPointOfCycle, Iso.trans_inv, Iso.symm_inv]
  rw [Category.assoc, IsPullback.isoPullback_hom_snd_assoc, Category.assoc, chart_evaluation]
  change (cycleFibrePullbackIso K z j).inv ≫ pullback.snd _ _ ≫ markedPointMap k Rᵤ J j ≫ _ = _
  exact (reassoc_of% cycleFibrePullbackIso_evaluation K z j) _

end
end ConjectureEGeometry.ProjectiveQuotient
