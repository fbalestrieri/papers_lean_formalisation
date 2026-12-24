import ConjectureE.SymmetricModels.Forget
import ConjectureE.SymmetricModels.MarkedCover
import ConjectureE.SymmetricModels.ProductGeometry
import ConjectureE.GeometricModels.MarkedResolution

/-! # The ordered configuration as a finite étale cover -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]

open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Atlas
variable {σ ι : Type} [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]

open GeometricModels
variable {m : ℕ}

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "R" => unordered p (i := i) (Fin m)
local notation "A" => (R ⁻¹ᵁ W)
local notation "C" => (∅ : Set (Equiv.Perm (Fin m)))

theorem forget_comp (j : Fin m) :
    forgetGlobal p (i := i) (Set.empty_subset (stabilizer j)) ≫
      ProjectiveQuotient.projection p j = R := by
  apply colimit.hom_ext
  intro U
  rw [← Category.assoc,chart_forgetGlobal,ProjectiveQuotient.projection,
    Category.assoc,chart_forgetGlobal,unordered,chart_forgetGlobal,← Category.assoc]
  unfold forgetChart
  rw [← Spec.map_comp]
  rfl

def mark (j : Fin m) : (A).toScheme ⟶
    ((ProjectiveQuotient.projection p (i := i) j) ⁻¹ᵁ W).toScheme :=
  IsOpenImmersion.lift (Scheme.Opens.ι _) ((A).ι ≫ forgetGlobal p (Set.empty_subset (stabilizer j)))
    (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      change (((A).ι ≫ _) ≫ ProjectiveQuotient.projection p j) z ∈ W
      rw [Category.assoc,forget_comp]
      exact z.property)

theorem mark_ι (j : Fin m) :
    mark p (i := i) j ≫ (ProjectiveQuotient.projection p j ⁻¹ᵁ W).ι =
      (A).ι ≫ forgetGlobal p (Set.empty_subset (stabilizer j)) :=
  IsOpenImmersion.lift_fac ..

theorem mark_over (j : Fin m) :
    mark p (i := i) j ≫ markedConfigurationMap p j = R ∣_ W := by
  apply (cancel_mono (W).ι).mp
  rw [Category.assoc,markedConfigurationMap,morphismRestrict_ι,← Category.assoc,mark_ι,
    Category.assoc,forget_comp,morphismRestrict_ι]

theorem restrict_over :
    (R ∣_ W) ≫ configurationStructure p (i := i) (Fin m) =
      (A).ι ≫ quotientStructure p (i := i) C := by
  rw [configurationStructure,← Category.assoc,morphismRestrict_ι,Category.assoc,
    unordered,forgetGlobal_over]

theorem marks_separate [CharZero k] (x y : S ⟶ (A).toScheme)
    (h : x ≫ (R ∣_ W) = y ≫ (R ∣_ W))
    (e : ∀ j : Fin m, x ≫ mark p (i := i) j = y ≫ mark p j) : x = y := by
  apply (cancel_mono (A).ι).mp
  apply ordered_ext p
  · rw [Category.assoc x,Category.assoc y,← restrict_over,← Category.assoc x,
      ← Category.assoc y,h]
  intro j
  have H := congrArg (· ≫ (ProjectiveQuotient.projection p j ⁻¹ᵁ W).ι) (e j)
  dsimp only at H
  rw [Category.assoc,Category.assoc y,mark_ι] at H
  rw [entry,← Category.assoc,← Category.assoc (y ≫ _),Category.assoc x,Category.assoc y,H]

instance restrict_surjective : Surjective (R ∣_ W) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip (unordered_surjective p)

theorem restrict_etale [CharZero k] [LocallyOfFiniteType p] [IsIntegral (A).toScheme]
    [IsIntegral (W).toScheme] [Smooth (configurationStructure p (i := i) (Fin m))] :
    Etale (R ∣_ W) := by
  haveI : IsDominant (R ∣_ W) := ⟨(R ∣_ W).surjective.denseRange⟩
  let B (j : Fin m) := Over.mk (markedConfigurationMap p (i := i) j)
  exact finite_markings (configurationStructure p (i := i) (Fin m)) _ B
    (fun j => (globalConfiguration_finite_etale p (i := i) j).1)
    (fun j => (globalConfiguration_finite_etale p (i := i) j).2)
    (mark p) (mark_over p) (marks_separate p)

theorem ordered_distinct [CharZero k] :
    BrauerGeometry.Ordered.Distinct (A).ι (entry p (i := i) (ι := Fin m)) := by
  intro L _ x
  rw [Scheme.Opens.range_ι]
  constructor
  · intro h
    exact (ordered_hit p x (IsLocalRing.closedPoint L)).mp (h ⟨_,rfl⟩)
  rintro h _ ⟨t,rfl⟩
  exact (ordered_hit p x t).mpr h

theorem restrict_fibre [CharZero k] [Nonempty (Fin m)] (x y : space L ⟶ (A).toScheme) :
    x ≫ (R ∣_ W) = y ≫ (R ∣_ W) ↔
      ∃ g : Equiv.Perm (Fin m), ∀ j, y ≫ (A).ι ≫ entry p j = x ≫ (A).ι ≫ entry p (g j) := by
  rw [← cancel_mono (W).ι,Category.assoc x,Category.assoc y,morphismRestrict_ι,
    ← Category.assoc x,← Category.assoc y,ordered_fibre]
  simp only [Category.assoc]

variable [IsProper p] [CharZero k] {l : Fin m}

/-- The ordered configuration associated with the marked resolution.
Its underlying product is formed over the original ground field. -/
def system (M : MarkedResolution p i l) (hp : Variety p)
    (hw : Nonempty (W).toScheme) :
    Ordered p (configurationStructure p (i := i) (Fin m)) (Fin m) := by
  haveI : Nonempty (Fin m) := ⟨l⟩
  haveI := M.variety.integral M.s
  haveI := M.variety.smooth
  haveI : IsIntegral (W).toScheme := isIntegral_of_isOpenImmersion M.o
  haveI : Smooth (configurationStructure p (i := i) (Fin m)) := by
    rw [← M.ho]
    infer_instance
  haveI := hp.geometricallyIntegral
  haveI := hp.smooth
  haveI := (ordered_geometry (ordered_product p (i := i) (ι := Fin m))).2
  haveI : IsIntegral (globalQuotient p C (i := i)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (quotientStructure p (i := i) C)
  haveI : Nonempty (A).toScheme := ⟨((R ∣_ W).surjective hw.some).choose⟩
  haveI := isIntegral_of_isOpenImmersion (A).ι
  haveI := restrict_etale p (i := i) (m := m)
  exact {
    P := globalQuotient p C (i := i)
    b := quotientStructure p (i := i) C
    π := entry p (i := i)
    product := ordered_product p
    U := (A).toScheme
    j := (A).ι
    distinct := ordered_distinct p
    q := R ∣_ W
    «over» := restrict_over p
    fibre := restrict_fibre p }

end Atlas
end
end ConjectureE.Symmetric
