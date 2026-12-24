import Transfer.ExteriorChow

/-! # Degree and rational points of an exterior product -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.ZeroCycles (imagePoint rationalClosedPoint)
open FreeAbelianGroup (coeff)
noncomputable section

namespace ConjectureE.Transfer.Weil.SchemeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I k : Type} [Fintype I] [Field k] [CharZero k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [∀ i, IsProper (p i)] [IsProper q] (D : SchemeProduct p q)

attribute [local instance] proj_proper
open ZeroCycle (degree sectionCycle point)

theorem degree_exterior (z : ∀ i, ZeroCycle (X i)) :
    degree q (D.exterior z) = ∏ i, degree (p i) (z i) := by
  classical
  let Ω := AlgebraicClosure k
  let E := D.coordinates (ZeroCycle.toBase k Ω)
  let H (i : I) := geometric (p i) Ω
  let f (i : I) (x : Points (p i) Ω) := coeff ((H i).proj x) (z i)
  let a := fun x : ∀ i, Points (p i) Ω => ∏ i, f i (x i)
  let S (i : I) := Set.Finite.toFinset ((H i).finite_support (z i))
  have hs : Function.support a ⊆ ↑(Fintype.piFinset S) := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => Set.Finite.mem_toFinset _ |>.mpr ?_
    exact fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  rw [← (geometric q Ω).sum_coeff]
  trans ∑ᶠ x, a x
  · exact finsum_eq_of_bijective E E.bijective (fun x => D.coeff_exterior z _)
  rw [finsum_eq_sum_of_support_subset _ hs]
  unfold a
  rw [← Finset.prod_univ_sum _ f]
  exact Finset.prod_congr rfl fun i _ =>
    (finsum_eq_sum _ ((H i).finite_support (z i))).symm.trans ((H i).sum_coeff (z i))

theorem degree_product (x : ∀ i, CH0 (p i)) :
    CH0.degree q (D.product x) = ∏ i, CH0.degree (p i) (x i) := by
  choose z hz using fun i => CH0.mk_surjective (p i) (x i)
  rw [← funext hz,D.product_mk]
  exact D.degree_exterior z

theorem exterior_sections (t : RationalPoint q) (x : ∀ i, RationalPoint (p i))
    (h : ∀ i, t.val ≫ (D.proj i).val = (x i).val) :
    D.exterior (fun i => sectionCycle (p i) (x i).val (x i).property) =
      sectionCycle q t.val t.property := by
  classical
  symm
  apply ZeroCycle.degree_rigid q
  · rw [D.degree_exterior,ZeroCycle.degree_sectionCycle]
    exact (Finset.prod_eq_one fun i _ => ZeroCycle.degree_sectionCycle _ _ _).symm
  intro u
  rw [D.coeff_exterior,RationalPoint.section_point q t]
  change coeff u (point (rationalClosedPoint q _ _)) ≤ _
  rw [ZeroCycle.coeff_point]
  split
  · next e =>
      subst u
      apply le_of_eq
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [RationalPoint.section_point (p i) (x i)]
      change coeff _ (point (rationalClosedPoint _ _ _)) = _
      rw [ZeroCycle.coeff_point,if_pos]
      apply Subtype.ext
      exact congrArg (fun f : Spec (.of k) ⟶ X i => f (IsLocalRing.closedPoint k)) (h i).symm
  · apply Finset.prod_nonneg
    intro i _
    rw [RationalPoint.section_point (p i) (x i)]
    exact ZeroCycle.coeff_nonneg (ZeroCycle.effective_point _) _

/-- On rational point classes the exterior product is the point of the
product with those coordinates. -/
theorem product_sections (t : RationalPoint q) (x : ∀ i, RationalPoint (p i))
    (h : ∀ i, t.val ≫ (D.proj i).val = (x i).val) :
    D.product (fun i => RationalPoint.cls (p i) (x i)) = RationalPoint.cls q t := by
  unfold RationalPoint.cls
  rw [product_mk,D.exterior_sections t x h]

end ConjectureE.Transfer.Weil.SchemeProduct
