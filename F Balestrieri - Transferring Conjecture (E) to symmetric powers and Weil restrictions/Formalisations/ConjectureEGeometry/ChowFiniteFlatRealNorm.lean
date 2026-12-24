import ConjectureEGeometry.ChowRamifiedClosedBaseChange
import ConjectureEGeometry.ChowPushforward
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Length-weighted pullback preserves complex norm cycles

Over a field with finite algebraic closure, a multiple of a closed point
is a norm whenever its degree is divisible by the degree of the closure.
The lift to the algebraic closure is a rational point. This proves norm
compatibility on integral cycles even in the presence of ramification.
-/

open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.FlatCurvePullback
open ZeroCycles ChowPushforward
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [Module.Finite k L] [IsAlgClosed L]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

/-- A closed point can be represented over the algebraic closure. -/
private theorem closurePoint (x : ClosedPoint X) :
    ∃ t : Spec (.of L) ⟶ X, t ≫ p = fieldExtensionMap L ∧ t (IsLocalRing.closedPoint L) = x.val := by
  let K : Type u := X.residueField x.val
  letI : Algebra k K := (baseFieldMap p x).hom.toAlgebra
  letI : Module.Finite k K := baseFieldMap_finite p x
  let e : K →ₐ[k] L := IsAlgClosed.lift
  let m := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he : m ≫ fieldExtensionMap (K := k) K = fieldExtensionMap L := by
    unfold m fieldExtensionMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    exact e.commutes a
  have hp : X.fromSpecResidueField x.val ≫ p = fieldExtensionMap K := by
    change _ = Spec.map (baseFieldMap p x)
    exact (Spec.map_preimage (X.fromSpecResidueField x.val ≫ p)).symm
  refine ⟨m ≫ X.fromSpecResidueField x.val, by rw [Category.assoc,hp,he], ?_⟩
  exact X.fromSpecResidueField_apply x.val (m (IsLocalRing.closedPoint L))

/-- A multiple of one closed point is a norm as soon as its degree is divisible by [L:k]. -/
theorem pointMultiple_mem_norm (x : ClosedPoint X) (a n : ℕ)
    (degree_eq : (a : ℤ) * pointDegree p x = (Module.finrank k L : ℤ) * n) :
    a • point x ∈ (norm L p).range := by
  obtain ⟨t,ht,hy⟩ := closurePoint (L := L) p x
  let v := liftedClosedPoint p t ht
  have hv : imagePoint (extensionProjection L p) v = x := Subtype.ext
    ((image_liftedClosedPoint p t ht).trans hy)
  have norm_eq : norm L p (point v) = multiplicity (extensionProjection L p) v • point x := by
    change pushforward _ _ = _
    rw [pushforward_point, hv]
  have deg : degree p (norm L p (n • point v)) = degree p (a • point x) := by
    rw [degree_norm, map_nsmul, show degree (extensionStructure L p) (point v) = 1 from
      rationalPoint_degree _ (liftedPoint p t ht) (liftedPoint_structure p t ht), nsmul_eq_mul, mul_one,
      map_nsmul, degree_point, nsmul_eq_mul, degree_eq]
  refine ⟨n • point v, ?_⟩
  rw [map_nsmul, norm_eq, smul_smul] at deg ⊢
  exact multiple_same_point p x deg

/-- Finite pullback of a norm lies in the norm subgroup. Flatness is needed
only for the later descent of the cycle map to rational equivalence. -/
theorem pullCycles_mem_norm (f : Y ⟶ X) [IsFinite f] (z : ZeroCycles.Cycle (scalarExtension L p)) :
    pullCycles f (norm L p z) ∈ (norm L (f ≫ p)).range := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg z h => simpa only [map_neg] using (norm L (f ≫ p)).range.neg_mem h
  | add z t hz ht => simpa only [map_add] using (norm L (f ≫ p)).range.add_mem hz ht
  | of u =>
    let x := imagePoint (extensionProjection L p) u
    let a := multiplicity (extensionProjection L p) u
    have d : (a : ℤ) * pointDegree p x = (Module.finrank k L : ℤ) * pointDegree (extensionStructure L p) u := by
      have h := degree_norm L p (point u)
      change degree p (pushforward (extensionProjection L p) (point u)) = _ at h
      simpa only [pushforward_point, map_nsmul, degree_point, nsmul_eq_mul] using h
    change pullCycles f (pushforward (extensionProjection L p) (point u)) ∈ _
    rw [pushforward_point, map_nsmul]
    change a • pullCycles f (FreeAbelianGroup.of x) ∈ _
    letI := Fintype.ofFinite (Incidence.closedAbove f x)
    rw [pullCycles, FreeAbelianGroup.lift_apply_of, Finset.smul_sum]
    apply AddSubgroup.sum_mem
    intro w _
    rw [smul_smul]
    apply pointMultiple_mem_norm (L := L) (f ≫ p) w.val _ (pointDegree (extensionStructure L p) u * multiplicity f w.val * fibreLength f w.val.val)
    rw [pointDegree_comp, w.property]
    push_cast
    linear_combination (multiplicity f w.val : ℤ) * (fibreLength f w.val.val : ℤ) * d

end
end ConjectureEGeometry.FlatCurvePullback
