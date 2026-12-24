import ConjectureE.CurveMap.CurveCompletion
import ConjectureE.CurveMap.BoundaryDivisor
import ConjectureEGeometry.ChowCorrespondence

/-! # A difference of fibres is rationally equivalent to zero

Complete the family map by a finite map to the target, then apply the norm
formula to the divisor on the completed curve. If the family is contracted
its pushforward vanishes already on cycles, by equality of the fibre degrees.
-/

open AlgebraicGeometry CategoryTheory ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.FlatCurvePullback
open scoped Polynomial

namespace ConjectureE
open ZeroCycle CurveMap
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem ZeroCycle.contracted_push [JacobsonSpace X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (g : Y ⟶ X) [LocallyOfFiniteType g]
    [Nonempty (closedPoints Y)] (hc : (Set.range g).Subsingleton)
    (z : ZeroCycle Y) (hz : degree p (push g z) = 0) : push g z = 0 := by
  let a := Classical.choice (inferInstance : Nonempty (closedPoints Y))
  let y : ClosedPoint X := ⟨g a.val, g.closePoints_subset_preimage_closedPoints a.property⟩
  have supp : push g z ∈ AddSubgroup.zmultiples (point y) := by
    clear hz
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of x =>
      change push g (point x) ∈ _
      have eq : (⟨g x.val, g.closePoints_subset_preimage_closedPoints x.property⟩ :
          ClosedPoint X) = y := Subtype.ext (hc (Set.mem_range_self x.val) (Set.mem_range_self a.val))
      rw [push_point, eq]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
    | neg x hx => simpa only [map_neg] using (AddSubgroup.zmultiples (point y)).neg_mem hx
    | add z t hz ht => simpa only [map_add] using (AddSubgroup.zmultiples (point y)).add_mem hz ht
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp supp
  rw [← hm, map_zsmul, zsmul_eq_mul] at hz
  have hm0 : m = 0 := by simpa using (mul_eq_zero.mp hz).resolve_right (degree_point_pos p y).ne'
  rw [← hm, hm0, zero_smul]

namespace Family
attribute [local instance] line_ft parameter_finite

theorem parameter_surjective (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] : Surjective (parameter k A) := by
  haveI : IsDominant (parameter k A) :=
    spec_dominant ((faithfulSMul_iff_algebraMap_injective _ _).mp inferInstance)
  exact surjective_of_isDominant_of_isClosed_range _ (parameter k A).isClosedMap.isClosed_range

theorem dimension_family (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] : topologicalKrullDim (Spec (.of A)) = 1 := by
  haveI := parameter_surjective k A
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans
    ((PrincipalBaseChange.ringKrullDim_of_integral_injective _ (parameter_injective (K := k) A)
      (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k[X] A)).to_isIntegral).trans
        (PrincipalDegree.polynomialDimension k))

abbrev familyCurve (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] : Curve where
  scheme := Spec (.of A)
  noetherian := by
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k[X] A
    infer_instance
  dimension := dimension_family k A

end Family
open Family

attribute [local instance] Family.line_ft Family.parameter_finite

variable [CharZero k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p]

include p in
omit [IsSeparated p] in
theorem finite_curve_principal (D : Curve.{u}) (b : D.scheme ⟶ X) [IsFinite b]
    (r : D.scheme.functionFieldˣ) :
    ZeroCycles.pushforward b (Chow.principalDivisor D r) ∈ Chow.rationalEquivalence X := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  haveI : IsNoetherian X := ⟨⟩
  apply Incidence.finite_pushRespects b p
  apply AddSubgroup.subset_closure
  let E : Chow.EmbeddedCurve D.scheme := ⟨D, 𝟙 _⟩
  exact ⟨E, r, DFunLike.congr_fun (ZeroCycles.pushforward_id (X := D.scheme)) _⟩

include p in
theorem nonconstant_family (C : Curve.{u}) (q : C.scheme ⟶ line k) [IsFinite q]
    [Surjective q] (g : C.scheme ⟶ X) [LocallyOfFiniteType g] [IsSeparated g]
    [JacobsonSpace X] (hg : g ≫ p = q ≫ lineBase k)
    (hn : ¬ (Set.range g).Subsingleton) :
    push g (pullCycles q (atCycle (0 : k) - atCycle (1 : k))) ∈
      Chow.rationalEquivalence X := by
  obtain ⟨D,j,b,hj,hb,e⟩ := CurveMap.complete C g p hn
  haveI := open_dominant j
  haveI := LocallyOfFiniteType.jacobsonSpace (b ≫ p)
  have he : j ≫ b ≫ p = q ≫ lineBase k := by rw [← Category.assoc, e, hg]
  obtain ⟨r, hr⟩ := completed_divisor_exists (b ≫ p) j q he
  rw [← push_congr e, push_comp, hr, push_eq_pushforward b]
  exact finite_curve_principal p D b r

/-- Each generator of the finite-family presentation is a rational
equivalence in the principal-divisor presentation. -/
theorem relations_le_rationalEquivalence : relations p ≤ Chow.rationalEquivalence X := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change FiberDifference p z at hz
  cases hz with
  | mk A g hg =>
    let C := familyCurve k A
    let q := parameter k A
    haveI := parameter_surjective k A
    haveI := LocallyOfFiniteType.jacobsonSpace p
    haveI := map_ft p g hg
    have e : fiber p g hg 0 - fiber p g hg 1 =
        push g (pullCycles q (atCycle (0 : k) - atCycle (1 : k))) := by
      rw [fiber_eq_push_pull, fiber_eq_push_pull, map_sub, map_sub]
    rw [SetLike.mem_coe, e]
    by_cases hc : (Set.range g).Subsingleton
    · haveI : Nonempty (closedPoints (Spec (.of A))) := by
        haveI := LocallyOfFiniteType.jacobsonSpace (q ≫ lineBase k)
        obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
          (Set.univ_nonempty (α := ↥(Spec (.of A)))) isOpen_univ.isLocallyClosed
        exact ⟨⟨x,hx⟩⟩
      have hd : degree p (push g (pullCycles q (atCycle (0 : k) - atCycle (1 : k)))) = 0 := by
        rw [← e, map_sub, degree_fiber, degree_fiber, sub_self]
      rw [contracted_push p g hc _ hd]
      exact (Chow.rationalEquivalence X).zero_mem
    · exact nonconstant_family p C q g hg hc

end
end ConjectureE
