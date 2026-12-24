import ConjectureE.ComparisonTheory.ComparisonBetti

/-! # Rigidity of the Kummer class on a connected complex parameter space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open ProjectiveSpace SheafLift Infinitesimal
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.KummerSequence
open Topology
open scoped unitInterval
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

open Hypersurface
theorem complex_id : sp (algebraMap ℂ ℂ) = 𝟙 _ := sp_id

def slice (p : X ⟶ Spec CField) (y : Pt q) : X ⟶ pullback p q :=
  pullback.lift (𝟙 X) (p ≫ morphism y) (by
    rw [Category.id_comp,Category.assoc,pt_over,complex_id]
    exact (Category.comp_id p).symm)

@[reassoc]
theorem slice_fst (p : X ⟶ Spec CField) (y : Pt q) :
    slice p y ≫ pullback.fst p q = 𝟙 X := pullback.lift_fst ..

@[reassoc]
theorem slice_snd (p : X ⟶ Spec CField) (y : Pt q) :
    slice p y ≫ pullback.snd p q = p ≫ morphism y := pullback.lift_snd ..

theorem slice_eq (p : X ⟶ Spec CField) (y : Pt q) :
    slice p y ≫ productMap p q = p := by
  rw [productMap,slice_fst_assoc]

theorem slice_apply (p : X ⟶ Spec CField) (y : Pt q) (x : Pt p) :
    (analyticMap (slice p y) (slice_eq p y)) x = productPt p q (x,y) := by
  apply Subtype.ext
  change morphism x ≫ slice p y = morphism (productPt p q (x,y))
  apply pullback.hom_ext
  · rw [Category.assoc,slice_fst,Category.comp_id,product_fst]
  · rw [Category.assoc,slice_snd,← Category.assoc,pt_over,complex_id,product_snd]
    exact Category.id_comp (morphism y)

theorem slice_homotopy (p : X ⟶ Spec CField) {y z : Pt q} (γ : Path y z) :
    Nonempty (TopCat.Homotopy (analyticMap (slice p y) (slice_eq p y))
      (analyticMap (slice p z) (slice_eq p z))) := by
  refine ⟨⟨⟨fun w => productPt p q (w.2,γ w.1),?_⟩,?_,?_⟩⟩
  · exact (product_continuous p q).comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
  · intro x
    change productPt p q (x,γ 0) = (analyticMap (slice p y) (slice_eq p y)) x
    rw [γ.source,slice_apply]
  · intro x
    change productPt p q (x,γ 1) = (analyticMap (slice p z) (slice_eq p z)) x
    rw [γ.target,slice_apply]

theorem rigid [Smooth p] [Smooth q] [IsSeparated p] [IsSeparated q] [QuasiCompact p]
    [QuasiCompact q] [AlgebraicGeometry.IsIntegral Y] [NeZero n] (h : Effaceable p n 1)
    (y z : Pt q) (a : RootTrace.H (pullback p q) n 2) :
    rootsPullback (slice p y) n 2 a = rootsPullback (slice p z) n 2 a := by
  haveI := Connected.path_connected q
  obtain ⟨H⟩ := slice_homotopy p (PathConnectedSpace.somePath y z)
  apply Comparison.betti_injective p n 2 h
  rw [Comparison.betti_pull _ (slice_eq p y),Comparison.betti_pull _ (slice_eq p z)]
  exact restrict_homotopy H _

end
end ConjectureE.ComparisonTheory
