import ConjectureE.SheafLift.ProjectiveBrauerDescent
import ConjectureE.ComparisonTheory.EnlargeProjective
import ConjectureE.GeometricCohomology.ProjectiveClosure

/-! # Admissibility and projective-space factors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.ComparisonTheory.Enlarge
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open ProjectiveSpace ConjectureEGeometry ConjectureEGeometry.AuxiliaryProduct SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X Y S T : Scheme.{0}} {m n d r : ℕ}

open SheafLift.LowDegree ZeroCycle GeometricCohomology SmoothDimension

theorem projective_fibres (k : Type) [Field k] (n : ℕ) :
    ProjectiveFibres (projectiveStructure k n) := by
  intro L hL h t
  exact ⟨n,⟨(projective_square t n).isoPullback.symm⟩⟩

variable (p : X ⟶ Spec (.of k)) (n : ℕ)

/-- Section given by a fixed rational point of projective space. -/
def sectionMap : X ⟶ parameterProduct p n :=
  pullback.lift (f := p) (g := projectiveStructure k n) (𝟙 X)
    (p ≫ affinePoint (RingHom.id k) (fun _ : Fin (n+1) => 1) 0 rfl)
    (by
      rw [Category.id_comp,Category.assoc,affinePoint_over]
      rw [show CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) from rfl,Spec.map_id,
        Category.comp_id])

theorem sectionMap_spec : sectionMap p n ≫ baseMap p n = 𝟙 X :=
  pullback.lift_fst ..

theorem fibres : ProjectiveFibres (baseMap p n) :=
  (projective_fibres k n).change (IsPullback.of_hasPullback p _).flip

theorem product_variety (hp : Variety p) : Variety (baseMap p n ≫ p) := by
  haveI := ProjectiveGraph.projective_dimension k n
  haveI := SmoothOfRelativeDimension.smooth n (projectiveStructure k n)
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := (fibres p n).integral
  haveI : Smooth (baseMap p n) := inferInstanceAs (Smooth (pullback.fst p _))
  exact ⟨inferInstance,projective p _ hp.projective ⟨n,𝟙 _,inferInstance,Category.id_comp _⟩,
    geometricallyIntegral_comp_of_smooth _ _⟩

theorem product_dimension [SmoothOfRelativeDimension m p] :
    SmoothOfRelativeDimension (m+n) (baseMap p n ≫ p) := by
  haveI := ProjectiveGraph.projective_dimension k n
  haveI : SmoothOfRelativeDimension n (baseMap p n) :=
    dimension_on_pullback (IsPullback.of_hasPullback p _).flip (ProjectiveGraph.projective_dimension k n)
  rw [Nat.add_comm]
  exact smoothOfRelativeDimension_comp n m _ _

variable [CharZero k]

theorem brauer (hp : Variety p) : BrauerSurjectiveOver p (baseMap p n) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := ProjectiveGraph.projective_dimension k n
  haveI := SmoothOfRelativeDimension.smooth n (projectiveStructure k n)
  haveI := ProjectiveSpace.proper k n
  haveI : Smooth (baseMap p n) := inferInstanceAs (Smooth (pullback.fst p _))
  haveI : IsProper (baseMap p n) := inferInstanceAs (IsProper (pullback.fst p _))
  exact projective_surjective_over p _ (fibres p n) (product_variety p n hp).projective

end
end ConjectureE.ComparisonTheory.Enlarge
