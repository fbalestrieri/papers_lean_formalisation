import ConjectureEGeometry.ChowNormalizationDegrees
import ConjectureEGeometry.PrincipalBaseChangeComponents
import ConjectureEGeometry.ChowGroup

/-! # Closed-point coefficients on a finite curve map

Over an affine neighbourhood of a target point the summands in proper
pushforward are exactly the primes of the source affine algebra over that
point. Their residue degrees and signed orders are computed on the same
coordinate algebras as the local field norm.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.ChowFiniteOrder
open ZeroCycles PrincipalOrders Chow
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
attribute [local instance] Classical.propDecidable

private theorem coeff_point {Y : Scheme.{u}} (x y : ClosedPoint Y) :
    FreeAbelianGroup.coeff x (point y) = if y = x then 1 else 0 := by
  classical
  simp [point, FreeAbelianGroup.coeff, Finsupp.single_apply]

/-- Coefficient of proper pushforward, with all closed points of its fibre as indices. -/
theorem coeff_push_fibre {X Y : Scheme.{u}} (g : X ⟶ Y) [IsProper g] (y : ClosedPoint Y)
    {J : Type u} [Fintype J] (e : J ≃ {x : ClosedPoint X // imagePoint g x = y}) (z : ZeroCycles.Cycle X) :
    FreeAbelianGroup.coeff y (pushforward g z) = ∑ j : J,
      FreeAbelianGroup.coeff (e j).val z * (multiplicity g (e j).val : ℤ) := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg z hz => simp only [map_neg, hz, neg_mul, Finset.sum_neg_distrib]
  | add z t hz ht => simp only [map_add, hz, ht, add_mul, Finset.sum_add_distrib]
  | of x =>
    change FreeAbelianGroup.coeff y (pushforward g (point x)) = _
    rw [pushforward_point, map_nsmul, coeff_point]
    change _ = ∑ j : J, FreeAbelianGroup.coeff (e j).val (point x) * _
    simp_rw [coeff_point]
    by_cases h : imagePoint g x = y
    · let j₀ := e.symm ⟨x,h⟩
      have hx : (e j₀).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)
      rw [if_pos h, Finset.sum_eq_single j₀, hx, if_pos rfl, one_mul, nsmul_eq_mul, mul_one]
      · intro t _ ht
        have ne : x ≠ (e t).val := fun he => ht (e.injective (Subtype.ext (he.symm.trans hx.symm)))
        simp [ne]
      · simp
    · rw [if_neg h, smul_zero, Finset.sum_eq_zero]
      intro t _
      have ne : x ≠ (e t).val := fun he => h (he ▸ (e t).property)
      simp [ne]

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g] (U : Y.Opens) (aff : IsAffineOpen U)
local notation "A" => Γ(Y,U)
local notation "B" => Γ(X,g ⁻¹ᵁ U)
abbrev curveChartAlgebra : Algebra A B := (g.app U).hom.toAlgebra
attribute [local instance] curveChartAlgebra
local instance chartFinite : Module.Finite A B := g.finite_app U aff

private theorem chart_square : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ aff.fromSpec = (aff.preimage g).fromSpec ≫ g :=
  by
    change Spec.map (g.app U) ≫ _ = _
    rw [g.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g aff (aff.preimage g) le_rfl

variable [JacobsonSpace X] (y : ClosedPoint Y) (hy : y.val ∈ U)
abbrev chartPrime := (aff.primeIdealOf ⟨y.val,hy⟩).asIdeal
local notation "P" => chartPrime U aff y hy
local instance : (P).IsMaximal := aff.primeIdealOf_isMaximal_of_isClosed ⟨y.val,hy⟩ y.property
abbrev chartPrimes := (P).primesOver B
abbrev chartPrimesFintype : Fintype (chartPrimes g U aff y hy) :=
  by
    letI := chartFinite g U aff
    exact (Algebra.QuasiFinite.finite_primesOver (S := B) P).fintype

/-- The actual prime above P, as a point of the source scheme. -/
def chartClosedAbove (Q : chartPrimes g U aff y hy) : ClosedPoint X := by
  letI := chartFinite g U aff
  letI : Q.val.IsPrime := Q.property.1
  letI : Q.val.LiesOver P := Q.property.2
  letI : Q.val.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) Q.val (by change (Q.val.under A).IsMaximal; rw [← (Ideal.liesOver_iff _ _).mp Q.property.2]; infer_instance)
  let q : PrimeSpectrum B := ⟨Q.val,Q.property.1⟩
  refine ⟨(aff.preimage g).fromSpec q,?_⟩
  change q ∈ (aff.preimage g).fromSpec ⁻¹' closedPoints X
  rw [(aff.preimage g).fromSpec.isOpenEmbedding.preimage_closedPoints]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr inferInstance

private theorem chartClosedAbove_image (Q : chartPrimes g U aff y hy) : imagePoint g (chartClosedAbove g U aff y hy Q) = y := by
  apply Subtype.ext
  let q : PrimeSpectrum B := ⟨Q.val,Q.property.1⟩
  change ((aff.preimage g).fromSpec ≫ g) q = _
  rw [← chart_square g U aff, Scheme.Hom.comp_apply]
  have hp : Spec.map (CommRingCat.ofHom (algebraMap A B)) q = aff.primeIdealOf ⟨y.val,hy⟩ :=
    PrimeSpectrum.ext ((Ideal.liesOver_iff _ _).mp Q.property.2).symm
  exact (congrArg (fun z => aff.fromSpec z) hp).trans (aff.fromSpec_primeIdealOf _)

/-- Finite-over-a-point scheme indices coincide with primes of the source chart over P. -/
def chartPrimesEquiv : chartPrimes g U aff y hy ≃ {x : ClosedPoint X // imagePoint g x = y} := by
  let m (Q : chartPrimes g U aff y hy) : {x : ClosedPoint X // imagePoint g x = y} :=
    ⟨chartClosedAbove g U aff y hy Q,chartClosedAbove_image g U aff y hy Q⟩
  apply Equiv.ofBijective m
  constructor
  · intro a b h
    apply Subtype.ext
    exact congrArg PrimeSpectrum.asIdeal ((aff.preimage g).fromSpec.isOpenEmbedding.injective (congrArg (fun c => c.val.val) h))
  · intro x
    have ex : g x.val.val = y.val := congrArg Subtype.val x.property
    have mem : x.val.val ∈ g ⁻¹ᵁ U := by change g x.val.val ∈ U; rwa [ex]
    let q := (aff.preimage g).primeIdealOf ⟨x.val.val,mem⟩
    have he : PrimeSpectrum.comap (algebraMap A B) q = aff.primeIdealOf ⟨y.val,hy⟩ := by
      have h := IsAffineOpen.comap_primeIdealOf_appLE U aff (g ⁻¹ᵁ U) (aff.preimage g) le_rfl mem
      rw [← g.app_eq_appLE] at h
      change PrimeSpectrum.comap (algebraMap A B) q = aff.primeIdealOf ⟨g x.val.val,mem⟩ at h
      exact h.trans (congrArg aff.primeIdealOf (Subtype.ext ex))
    refine ⟨⟨q.asIdeal,q.isPrime,(Ideal.liesOver_iff _ _).mpr (congrArg PrimeSpectrum.asIdeal he).symm⟩,?_⟩
    exact Subtype.ext (Subtype.ext ((aff.preimage g).fromSpec_primeIdealOf _))

/-- The residue degree of the actual map at a point in the chart is the
inertia degree of the two ideals, including at a singular point. -/
theorem chartClosedAbove_degree (Q : chartPrimes g U aff y hy) :
    multiplicity g (chartClosedAbove g U aff y hy Q) = (P).inertiaDeg Q.val := by
  letI := chartFinite g U aff
  let hQ := (Ideal.liesOver_iff _ _).mp Q.property.2
  letI : Q.val.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) Q.val
    (by change (Q.val.under A).IsMaximal; rw [← hQ]; infer_instance)
  let q : PrimeSpectrum B := ⟨Q.val,Q.property.1⟩
  have he := congrArg (fun t => degreeAt t q) (chart_square g U aff).symm
  simp only [degreeAt_comp, degreeAt_immersion (aff.preimage g).fromSpec,
    degreeAt_immersion aff.fromSpec, one_mul, mul_one] at he
  exact he.trans ((spec_residueDegree Q.val).trans (congrArg (fun t => Ideal.inertiaDeg t Q.val) hQ.symm))

omit [JacobsonSpace X] in
/-- The order on the curve stalk is the signed ring-theoretic order in its affine localization. -/
theorem order_at_affine_prime (C : Curve.{u}) (V : C.scheme.Opens) (hV : IsAffineOpen V) [Nonempty V]
    (q : PrimeSpectrum Γ(C.scheme,V)) (f : C.scheme.functionFieldˣ)
    (a b : Γ(C.scheme,V)) (ha : a ≠ 0) (hb : b ≠ 0)
    (rep : f.val = algebraMap _ C.scheme.functionField a / algebraMap _ C.scheme.functionField b) :
    order C (hV.fromSpec q) f = PrincipalBaseChange.ordDifference (Localization.AtPrime q.asIdeal)
      (algebraMap _ _ a) (algebraMap _ _ b) := by
  let R := Γ(C.scheme,V)
  let T := C.scheme.presheaf.stalk (hV.fromSpec q)
  let x : V := ⟨hV.fromSpec q,by
    exact (congrArg (fun T : C.scheme.Opens => hV.fromSpec q ∈ T) hV.opensRange_fromSpec).mp ⟨q,rfl⟩⟩
  letI : Algebra R T := TopCat.Presheaf.algebra_section_stalk C.scheme.presheaf x
  letI : IsLocalization.AtPrime T q.asIdeal := hV.isLocalization_stalk' q x.property
  letI := functionField_isScalarTower C.scheme V x
  let e := IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) T
  have ho (r : R) : Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ r) = Ring.ord T (algebraMap R T r) :=
    (PrincipalBaseChange.ord_equiv e.toRingEquiv (algebraMap R _ r)).trans (congrArg _ (e.commutes r))
  have inj := IsLocalization.injective T q.asIdeal.primeCompl_le_nonZeroDivisors
  rw [order, rep, IsScalarTower.algebraMap_apply R T C.scheme.functionField a,
    IsScalarTower.algebraMap_apply R T C.scheme.functionField b,
    PrincipalBaseChange.log_ordFrac_div (by simpa only [map_zero] using inj.ne ha) (by simpa only [map_zero] using inj.ne hb)]
  unfold PrincipalBaseChange.ordDifference
  rw [ho a, ho b]

/-- Coefficient of the proper pushforward of an arbitrary principal divisor,
indexed by the actual primes over the target closed point. -/
theorem coeff_push_principal_on_affine (C D : Curve.{u}) (v : C.scheme ⟶ D.scheme) [IsFinite v]
    [JacobsonSpace C.scheme] (W : D.scheme.Opens) (hw : IsAffineOpen W) [Nonempty (v ⁻¹ᵁ W)]
    (t : ClosedPoint D.scheme) (ht : t.val ∈ W) (f : C.scheme.functionFieldˣ)
    (a b : Γ(C.scheme,v ⁻¹ᵁ W)) (ha : a ≠ 0) (hb : b ≠ 0)
    (rep : f.val = algebraMap _ C.scheme.functionField a / algebraMap _ C.scheme.functionField b) :
    letI := chartPrimesFintype v W hw t ht
    FreeAbelianGroup.coeff t (pushforward v (principalDivisor C f)) =
      ∑ Q : chartPrimes v W hw t ht, PrincipalBaseChange.ordDifference (Localization.AtPrime Q.val)
        (algebraMap _ _ a) (algebraMap _ _ b) * ((chartPrime W hw t ht).inertiaDeg Q.val : ℤ) := by
  letI := chartPrimesFintype v W hw t ht
  rw [coeff_push_fibre v t (chartPrimesEquiv v W hw t ht)]
  apply Finset.sum_congr rfl
  intro Q _
  change FreeAbelianGroup.coeff (chartClosedAbove v W hw t ht Q) (principalDivisor C f) * _ = _
  erw [principalDivisor_coeff C f (chartClosedAbove v W hw t ht Q)]
  change order C ((hw.preimage v).fromSpec (⟨Q.val,Q.property.1⟩ : PrimeSpectrum _)) f *
    (multiplicity v (chartClosedAbove v W hw t ht Q) : ℤ) = _
  rw [chartClosedAbove_degree, order_at_affine_prime C _ _ _ f a b ha hb rep]

end
end ConjectureEGeometry.ChowFiniteOrder
