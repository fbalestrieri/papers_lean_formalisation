import Transfer.WeilExteriorExtension
import Transfer.PushdownCriterion

/-! # The point criterion on finite products

Primary orthogonality passes to each projection. The global approximants
are multiplied by the exterior product, with unchanged modulus.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer.Weil.SchemeProduct
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000

variable {I k : Type} [Field k] [NumberField k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [∀ i, IsProper (p i)] [IsProper q] (D : SchemeProduct p q)

/-- Project an adelic point to the i-th factor. -/
def project (t : Adelic.Points q) (i : I) : Adelic.Points (p i) := fun v =>
  RationalPoint.image _ _ ((D.scalar v.FieldAt).proj i).val ((D.scalar v.FieldAt).proj i).property
    (t v)

theorem project_primary {t : Adelic.Points q} {P : Finset ℕ}
    (ht : PrimaryOrthogonal q P t) (i : I) :
    PrimaryOrthogonal (p i) P (D.project t i) := by
  intro b hb
  have hc : Primary P (brauerPullback (D.proj i).val b) := by
    obtain ⟨r,hr⟩ := hb
    exact ⟨r,by rw [← map_nsmul,hr,map_zero]⟩
  refine Eq.trans ?_ (ht _ hc)
  rw [completedBrauerManin_targets,completedBrauerManin_targets]
  apply finsum_congr
  intro v
  apply congrArg (canonical k v)
  change brauerPullback (((t v).val ≫ ((D.scalar v.FieldAt).proj i).val) ≫
    projection v.FieldAt (p i)) b = _
  rw [Category.assoc,D.scalar_proj,← Category.assoc,brauerPullback_comp,AddMonoidHom.comp_apply]

include D in
theorem pointApproximationAt [Fintype I] {n : ℕ+} {P : Finset ℕ}
    (h : ∀ i, PointApproximationAt (p i) n P) :
    PointApproximationAt q n P := by
  intro S hS t ht
  choose a ha hm using fun i => h i S hS (D.project t i) (D.project_primary ht i)
  refine ⟨D.product a,?_,?_⟩
  · rw [D.degree_product]
    exact Finset.prod_eq_one fun i _ => ha i
  intro v hv
  rw [D.scalarExtension_product]
  have hs := (D.scalar v.FieldAt).product_sections (t v) (fun i => D.project t i v)
    (fun _ => rfl)
  rw [← hs]
  exact (D.scalar v.FieldAt).product_congr _ _ _ (fun i => hm i v hv)

end
end ConjectureE.Transfer.Weil.SchemeProduct
