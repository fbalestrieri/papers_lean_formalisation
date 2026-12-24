import ConjectureE.Adelic.ConfigurationOpen

/-! # Embedding the generic branches into the marked configuration -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

open FreeAbelianGroup (coeff)

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}

theorem reduced_coeff {Z : Finset (ClosedPoint X)} {x : ClosedPoint X} (hx : x ∈ Z) :
    coeff x (reduced Z) = 1 := by
  classical
  rw [reduced,map_sum,Finset.sum_eq_single_of_mem x hx]
  · simp [coeff_point]
  · exact fun y _ hy => by rw [coeff_point,if_neg hy]

attribute [local instance] Ideal.Quotient.field

theorem fibre_contains (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [Module.Finite K A] (j : Spec (.of A) ⟶ X) [IsClosedImmersion j]
    {Z : Finset (ClosedPoint X)} (h : PrincipalDegree.fibreCycle K A j = reduced Z)
    {x : ClosedPoint X} (hx : x ∈ Z) :
    x.val ∈ Set.range j := by
  classical
  by_contra hn
  have zero : coeff x (PrincipalDegree.fibreCycle K A j) = 0 := by
    rw [PrincipalDegree.fibreCycle,map_sum]
    apply Finset.sum_eq_zero
    intro m _
    let y := ZeroCycles.imagePoint (PrincipalDegree.residueImmersion A j m)
      (ZeroCycles.Localization.fieldPoint (PrincipalDegree.Residue A m))
    have ne : y ≠ x := by
      rintro rfl
      exact hn ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m.asIdeal))
        (IsLocalRing.closedPoint (PrincipalDegree.Residue A m)),rfl⟩
    change coeff x (PrincipalDegree.multiplicity m • point y) = 0
    rw [map_nsmul,coeff_point,if_neg ne,smul_zero]
  rw [h,reduced_coeff hx] at zero
  exact one_ne_zero zero

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed

variable {k σ : Type} [Field k] [CharZero k] [Algebra k K] [CharZero K]
    {p : X ⟶ Spec (.of k)} {s : Y ⟶ Spec (.of k)} [IsProper p]
    (D : Adelic.FlatDiagram s p) {m : ℕ}
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i] (j : Fin m)

/-- The marked configuration yields a simultaneous lift of every geometric branch
lying over its reduced support. -/
theorem generic_lifts (chart : D.ConfigurationOpen i j)
    (Z : Finset (ClosedPoint (extended K p)))
    (hd : degree (structureMap K p) (reduced Z) = (m : ℤ)) :
    ∃ t : Spec (.of K) ⟶ Y, t ≫ s = base k K ∧
      ∀ (L : Type) [Field L] [Algebra K L] (g : Spec (.of L) ⟶ extended K p)
        [IsClosedImmersion g], g ≫ structureMap K p = base K L →
        ZeroCycles.imagePoint g (ZeroCycles.Localization.fieldPoint L) ∈ Z →
        ∃ b : Spec (.of L) ⟶ D.source, b ≫ D.left = base K L ≫ t ∧
          b ≫ D.right = g ≫ ZeroCycle.projection K p := by
  obtain ⟨o,w,_,ho,sq,ev⟩ := chart
  obtain ⟨y,hy,⟨P⟩⟩ := exists_fixedConfiguration p (i := i) K m j
    (Nat.zero_lt_of_lt j.isLt) Z hd
  refine ⟨y ≫ o, by rw [Category.assoc,ho]; exact hy,?_⟩
  intro L _ _ g _ hg hx
  obtain ⟨a,ha⟩ := lift_field P.immersion g (fibre_contains K P.immersion P.cycle_eq hx)
  obtain ⟨b,hb,he⟩ := P.exists_marked_cartesian
  have comm : a ≫ base K P.ring = base K L := by
    rw [← hg,← ha,Category.assoc]
    exact congrArg (a ≫ ·) P.immersion_over.symm
  refine ⟨a ≫ b ≫ w,?_,?_⟩
  · rw [Category.assoc, (hb.paste_horiz sq).w, ← Category.assoc]
    exact congrArg (· ≫ y ≫ o) comm
  · rw [Category.assoc, Category.assoc, ev, he, ← Category.assoc, ha]
    rfl

end
end ConjectureE.Disc
