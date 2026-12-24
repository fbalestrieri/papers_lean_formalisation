import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Analysis.Complex.Basic

/-! # The topology on complex points

A point is a scheme morphism from `Spec ℂ`. On affine schemes the topology is
pointwise convergence of the characters with values in ℂ. The final topology
extends the construction to schemes and makes postcomposition by scheme
morphisms continuous.
-/

open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.ComplexPoints
noncomputable section

abbrev CField := CommRingCat.of ℂ

def AffinePoints (A : CommRingCat.{0}) := A ⟶ CField

def evaluator {A : CommRingCat.{0}} (f : AffinePoints A) : A → ℂ := fun a => CommRingCat.Hom.hom (R := A) (S := CField) f a

instance (A : CommRingCat.{0}) : TopologicalSpace (AffinePoints A) :=
  .induced evaluator inferInstance

private theorem continuous_into_affine {A : CommRingCat.{0}} {T : Type*} [TopologicalSpace T]
    (f : T → AffinePoints A) : Continuous f ↔ ∀ a : A, Continuous (fun t => evaluator (f t) a) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- The locally ringed scheme points; for a rational scheme the structure
map automatically agrees with the unique embedding of ℚ in ℂ. -/
def Points (X : Scheme.{0}) := Spec CField ⟶ X

def chart {A : CommRingCat.{0}} {X : Scheme.{0}} (j : Spec A ⟶ X) (v : AffinePoints A) : Points X :=
  Spec.map v ≫ j

abbrev Chart (X : Scheme.{0}) := Σ A : CommRingCat.{0}, Spec A ⟶ X

instance (X : Scheme.{0}) : TopologicalSpace (Points X) :=
  ⨆ j : Chart X, TopologicalSpace.coinduced (chart j.2) inferInstance

/-- The defining final topology allows continuity to be checked on every
affine parameter space. -/
theorem continuous_iff_charts {X : Scheme.{0}} {T : Type*} [TopologicalSpace T] (f : Points X → T) :
    Continuous f ↔ ∀ (A : CommRingCat.{0}) (j : Spec A ⟶ X), Continuous (f ∘ chart j) := by
  change @Continuous _ _ (⨆ j : Chart X, TopologicalSpace.coinduced (chart j.2) inferInstance) _ f ↔ _
  rw [continuous_iSup_dom]
  simp only [continuous_coinduced_dom, Sigma.forall]

@[fun_prop] theorem continuous_chart {A : CommRingCat.{0}} {X : Scheme.{0}} (j : Spec A ⟶ X) :
    Continuous (chart j) := continuous_iff_coinduced_le.mpr (le_iSup_of_le (⟨A, j⟩ : Chart X) le_rfl)

/-- Postcomposition with a scheme morphism is continuous. -/
def map {X Y : Scheme.{0}} (f : X ⟶ Y) : C(Points X, Points Y) where
  toFun x := x ≫ f
  continuous_toFun := by
    apply (continuous_iff_charts _).mpr
    intro A j
    simpa only [Function.comp_def, chart, Category.assoc] using continuous_chart (j ≫ f)

/-- Full faithfulness of `Spec` identifies the affine point topology with
pointwise complex convergence. -/
def affineHomeomorph (A : CommRingCat.{0}) : Points (Spec A) ≃ₜ AffinePoints A where
  toEquiv := Spec.homEquiv
  continuous_toFun := by
    apply (continuous_iff_charts _).mpr
    intro B j
    obtain ⟨φ, rfl⟩ := Spec.map_surjective j
    apply (continuous_into_affine _).mpr
    intro a
    have h := (continuous_into_affine (id : AffinePoints B → AffinePoints B)).mp continuous_id (φ a)
    change Continuous (fun t : AffinePoints B => (Spec.preimage (Spec.map t ≫ Spec.map φ)).hom a)
    simpa only [← Spec.map_comp, Spec.preimage_map] using h
  continuous_invFun := by
    simpa only [chart, Category.comp_id] using continuous_chart (𝟙 (Spec A))

private def cpoint : PrimeSpectrum ℂ := ⟨⊥, inferInstance⟩

/-- The support in the Zariski space of a complex scheme point. -/
def carrier {X : Scheme.{0}} (f : Points X) : X := (show Spec CField ⟶ X from f) cpoint

/-- The carrier map is continuous for the Zariski topology. -/
theorem continuous_carrier {X : Scheme.{0}} : Continuous (@carrier X) := by
  apply (continuous_iff_charts _).mpr
  intro A j
  change Continuous ((fun x : Spec A => j x) ∘ (fun f : AffinePoints A => PrimeSpectrum.comap (CommRingCat.Hom.hom (R := A) (S := CField) f) cpoint))
  apply j.continuous.comp
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro s ⟨a, rfl⟩
  have he : Continuous (fun t : AffinePoints A => evaluator t a) :=
    (continuous_apply a).comp (continuous_induced_dom (f := @evaluator A))
  exact (isClosed_eq he (continuous_const (y := (0 : ℂ)))).isOpen_compl

end
end ConjectureEGeometry.ComplexPoints
