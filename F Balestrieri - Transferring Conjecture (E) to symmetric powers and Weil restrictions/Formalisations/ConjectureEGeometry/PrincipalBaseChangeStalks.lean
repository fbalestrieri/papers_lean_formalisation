import ConjectureEGeometry.PrincipalBaseChangeCycles

/-! # Maximal ideals of stalks above closed points

A discrete reduced fibre has fields for stalks. The cartesian square defining
the residue fibre then identifies the extended maximal ideal with the maximal
ideal upstairs. This applies above closed points after any field extension in
characteristic zero.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
namespace ConjectureEGeometry.PrincipalBaseChange
open PrincipalOrders ZeroCycles ZeroCycles.Localization ZeroCycles.LocalizationFibre
noncomputable section
universe u

/-- The stalk on a discrete reduced scheme is a field. -/
private theorem isField_stalk_of_discrete (P : Scheme.{u}) [DiscreteTopology P] [IsReduced P] (z : P) :
    IsField (P.presheaf.stalk z) := by
  apply isField_stalk_of_closure_mem_irreducibleComponents
  rw [closure_singleton]
  refine ⟨isIrreducible_singleton, ?_⟩
  intro t ht sub
  exact fun b hb => (ht.2.subsingleton hb (sub rfl))

/-- A local quotient of a stalk, tested against the cartesian residue-field square.
Discrete reduced fibres have fields for stalks, forcing the residue ideal to
extend to the entire maximal ideal. -/
theorem map_maximalIdeal_of_field_fibre {X Y P : Scheme.{u}} (f : Y ⟶ X) (y : Y)
    (i : P ⟶ Y) [IsPreimmersion i] (r : P ⟶ Spec (X.residueField (f y)))
    (pb : IsPullback i r f (X.fromSpecResidueField (f y)))
    (fields : ∀ t : P, IsField (P.presheaf.stalk t)) :
    (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom = maximalIdeal (Y.presheaf.stalk y) := by
  let A := X.presheaf.stalk (f y)
  let B := Y.presheaf.stalk y
  let I := (maximalIdeal A).map (f.stalkMap y).hom
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (f.stalkMap y).hom).ne
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let q : Spec (.of (B ⧸ I)) ⟶ Y := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Y.fromSpecStalk y
  let a : A →+* (B ⧸ I) := (Ideal.Quotient.mk I).comp (f.stalkMap y).hom
  let e : (A ⧸ maximalIdeal A) →+* (B ⧸ I) := Ideal.Quotient.lift _ a (fun z hz =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz))
  let s : Spec (.of (B ⧸ I)) ⟶ Spec (X.residueField (f y)) := Spec.map (CommRingCat.ofHom e)
  have w : q ≫ f = s ≫ X.fromSpecResidueField (f y) := by
    change (_ ≫ Y.fromSpecStalk y) ≫ f = _ ≫ Spec.map (X.residue (f y)) ≫ X.fromSpecStalk (f y)
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  let l := pb.lift q s w
  have hl : l ≫ i = q := pb.lift_fst ..
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := IsClosedImmersion.spec_of_quotient_mk (R := B) I
  haveI : IsPreimmersion (l ≫ i) := by rw [hl]; unfold q; infer_instance
  haveI : IsPreimmersion l := IsPreimmersion.of_comp l i
  let c := IsLocalRing.closedPoint (B ⧸ I)
  let z := l c
  let st := (l.stalkMap c ≫ (stalkClosedPointIso (.of (B ⧸ I))).hom).hom
  letI := (fields z).toField
  have surj : Function.Surjective st := (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of (B ⧸ I))).hom).2.comp (l.stalkMap_surjective c)
  haveI : I.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr ((RingEquiv.ofBijective st ⟨st.injective, surj⟩).symm.isField (fields z))
  exact IsLocalRing.eq_maximalIdeal inferInstance

variable {K : Type u} [Field K] [CharZero K] (F : Type u) [Field F] [Algebra K F]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]

/-- This assertion applies to every field extension in characteristic zero,
including archimedean and nonarchimedean completions. -/
theorem projection_map_maximalIdeal (y : scalarExtension F p)
    (hy : IsClosed {extensionProjection F p y}) :
    (maximalIdeal (X.presheaf.stalk (extensionProjection F p y))).map ((extensionProjection F p).stalkMap y).hom =
      maximalIdeal ((scalarExtension F p).presheaf.stalk y) := by
  let x : ClosedPoint X := ⟨extensionProjection F p y, hy⟩
  let L : Type u := X.residueField x.val
  letI : Field L := inferInstanceAs (Field (X.residueField x.val))
  letI : Algebra K (X.residueField x.val) := (baseFieldMap p x).hom.toAlgebra
  letI : Module.Finite K (X.residueField x.val) := baseFieldMap_finite p x
  letI := isClosed_singleton_iff_isClosedImmersion.mp hy
  let i := X.fromSpecResidueField x.val
  let hi : i ≫ p = fieldExtensionMap (K := K) L := (Spec.map_preimage _).symm
  let B := F ⊗[K] L
  letI : IsArtinianRing B := isArtinian_of_tower F inferInstance
  letI := tensor_etale K F L
  letI : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field F B
  apply map_maximalIdeal_of_field_fibre (extensionProjection F p) y (tensorImmersion (L := L) F p i hi) (tensorToSource (L := L) F) (tensorImmersion_isPullback (L := L) F p i hi)
  haveI : DiscreteTopology (Spec (.of B)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum B))
  exact isField_stalk_of_discrete (Spec (.of B))

end
end ConjectureEGeometry.PrincipalBaseChange
