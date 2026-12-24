import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import ConjectureEGeometry.PrincipalBaseChange
import ConjectureEGeometry.LocalBaseChange

/-! # Coefficients after scalar extension and dimensions of curve covers

The factors in the tensor fibre enumerate the closed points over a closed
point of the original scheme. In characteristic zero each occurs with
multiplicity one. An integral scheme admitting a surjective locally
quasi-finite map to a curve has dimension one.
-/
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Classical
namespace ConjectureEGeometry.PrincipalBaseChange
open ZeroCycles ZeroCycles.Localization ZeroCycles.LocalizationFibre PrincipalOrders
noncomputable section
universe u
attribute [local instance] specializationOrder

variable {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] [Module.Finite K L]
    (F : Type u) [Field F] [Algebra K F] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (i : Spec (.of L) ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = fieldExtensionMap L)

private theorem coeff_point {Y : Scheme.{u}} (a b : ClosedPoint Y) :
    FreeAbelianGroup.coeff b (point a) = if a = b then (1 : ℤ) else 0 := by
  classical
  change FreeAbelianGroup.toFinsupp (.of a) b = _
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply]

/-- The coefficient of the scalar extension of one field-valued closed point is
one precisely on its fibre. -/
theorem coeff_fibreCycle (y : ClosedPoint (scalarExtension F p)) :
    FreeAbelianGroup.coeff y (fibreCycle F p i hi) =
      if extensionProjection F p y.val = i (IsLocalRing.closedPoint L) then (1 : ℤ) else 0 := by
  classical
  let v (j : Factor K F L) : ClosedPoint (scalarExtension F p) :=
    imagePoint (factorImmersion F p i hi j.asIdeal) (fieldPoint (FactorField K F L j))
  have inject : Function.Injective v := by
    intro j k e
    by_contra h
    exact factorImmersion_distinct F p i hi (fun a => h (MaximalSpectrum.ext a)) _ _ (congrArg Subtype.val e)
  have lies (j : Factor K F L) : extensionProjection F p (v j).val = i (IsLocalRing.closedPoint L) :=
    factorImmersion_liesOver F p i hi _ _
  change FreeAbelianGroup.coeff y (∑ j, point (v j)) = _
  rw [map_sum]
  simp_rw [coeff_point]
  by_cases h : extensionProjection F p y.val = i (IsLocalRing.closedPoint L)
  · rw [if_pos h]
    obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback (tensorImmersion_isPullback F p i hi) y.val
        (IsLocalRing.closedPoint L) h
    letI : IsArtinianRing (F ⊗[K] L) := isArtinian_of_tower F inferInstance
    let j := IsArtinianRing.primeSpectrumEquivMaximalSpectrum q
    have hj : v j = y := by
      apply Subtype.ext
      change factorImmersion F p i hi j.asIdeal _ = _
      rw [factorImmersion_apply]
      exact hq
    subst y
    simp only [inject.eq_iff]
    simp
  · rw [if_neg h]
    have ne (j : Factor K F L) : v j ≠ y := fun hj => h (hj ▸ lies j)
    simp [ne]

/-- A coefficient of a localized arbitrary cycle equals the coefficient below it
whenever its image is the indicated closed point. -/
theorem coeff_localize [LocallyOfFiniteType p] (y : ClosedPoint (scalarExtension F p)) (x : ClosedPoint X)
    (hxy : extensionProjection F p y.val = x.val) (z : ZeroCycles.Cycle X) :
    FreeAbelianGroup.coeff y (localize F p z) = FreeAbelianGroup.coeff x z := by
  classical
  suffices hh : (FreeAbelianGroup.coeff y).comp (localize F p) = FreeAbelianGroup.coeff x from DFunLike.congr_fun hh z
  apply FreeAbelianGroup.lift_ext
  intro a
  change FreeAbelianGroup.coeff y (localize F p (point a)) = FreeAbelianGroup.coeff x (point a)
  rw [localize_point, coeff_point]
  letI : Algebra K (X.residueField a.val) := (baseFieldMap p a).hom.toAlgebra
  letI : Module.Finite K (X.residueField a.val) := baseFieldMap_finite p a
  letI := isClosed_singleton_iff_isClosedImmersion.mp a.property
  change FreeAbelianGroup.coeff y (fibreCycle (L := X.residueField a.val) F p (X.fromSpecResidueField a.val) (Spec.map_preimage _).symm) = _
  rw [coeff_fibreCycle, Scheme.fromSpecResidueField_apply, hxy]
  simp [eq_comm, Subtype.ext_iff]

/-- Quasi-finite morphisms are strictly monotone for the specialization order:
two comparable points in the same discrete fibre agree. -/
theorem dimension_le_of_quasiFinite {Y Z : Scheme.{u}} (g : Y ⟶ Z) [LocallyQuasiFinite g] :
    topologicalKrullDim Y ≤ topologicalKrullDim Z := by
  have strict : StrictMono g := by
    intro a b hab
    have spec := Scheme.le_iff_specializes.mp hab.le
    apply lt_of_le_of_ne (Scheme.le_iff_specializes.mpr (g.base.hom.map_specializes spec))
    intro eq
    exact hab.ne ((g.isDiscrete_preimage_singleton (g a)).eq_of_specializes spec eq.symm rfl).symm
  exact (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).le.trans
    ((Order.krullDim_le_of_strictMono g strict).trans (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z))).symm.le)

/-- A nontrivial irreducible scheme contains a chain of length one, ending at its generic point. -/
theorem one_le_dimension (Y : Scheme.{u}) [IsIntegral Y] [Nontrivial Y] : 1 ≤ topologicalKrullDim Y := by
  obtain ⟨y, hy⟩ := exists_ne (genericPoint Y)
  have lt : y < genericPoint Y := lt_of_le_of_ne (Scheme.le_iff_specializes.mpr ((genericPoint_spec Y).specializes trivial)) hy
  let first : LTSeries Y := RelSeries.singleton _ y
  let chain := first.snoc (genericPoint Y) lt
  exact (Order.LTSeries.length_le_krullDim chain).trans (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).symm.le

/-- An integral scheme quasi-finite and surjective over a curve also has dimension one. -/
theorem dimension_of_curve_cover {Y : Scheme.{u}} [IsIntegral Y] {C : Curve.{u}} (g : Y ⟶ C.scheme)
    [Surjective g] [LocallyQuasiFinite g] : topologicalKrullDim Y = 1 := by
  haveI : Nontrivial C.scheme := by
    by_contra! h
    haveI : Subsingleton C.scheme := h
    have dim := topologicalKrullDim_zero_of_discreteTopology C.scheme
    rw [C.dimension] at dim
    norm_num at dim
  haveI : Nontrivial Y := g.surjective.nontrivial
  exact le_antisymm ((dimension_le_of_quasiFinite g).trans C.dimension.le) (one_le_dimension Y)

end
end ConjectureEGeometry.PrincipalBaseChange
