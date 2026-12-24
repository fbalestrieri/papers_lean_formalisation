import ConjectureE.Core.Chow

/-!
# Scalar extension and transfer

Use scheme pullbacks and the Artinian fundamental cycle for each closed
point. Prove the degree identities and compute transfer after restriction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section

namespace ConjectureE

universe u

variable {K L F : Type u} [Field K] [Field L] [Field F] {X Y : Scheme.{u}}

namespace ZeroCycle

/-- Over a one-point spectrum the degree determines a cycle. -/
theorem eq_spec (z : ZeroCycle (Spec (.of K))) :
    z = degree (𝟙 (Spec (.of K))) z • point (specPoint K) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero, zero_smul]
  | of x =>
    have h : x = specPoint K := Subtype.ext (Subsingleton.elim _ _)
    subst x
    change point (specPoint K) = degree _ (point _) • _
    rw [spec_degree, one_smul]
  | neg x hx => rw [map_neg, neg_smul, ← hx]
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]

variable (L) [Algebra K L] (p : X ⟶ Spec (.of K))

theorem degree_restrictScalars (q : Y ⟶ Spec (.of L)) (z : ZeroCycle Y) :
    degree (q ≫ toBase K L) z = Module.finrank K L • degree q z := by
  suffices degree (q ≫ toBase K L) = Module.finrank K L • degree q from
    DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  change degree _ (point x) = Module.finrank K L • degree q (point x)
  rw [degree_point, degree_point, residueMap, ← Category.assoc, toBase, Spec.preimage_comp,
    Spec.preimage_map, CommRingCat.hom_comp, fieldDegree_comp, nsmul_eq_mul, Nat.cast_mul]
  change (fieldDegree (algebraMap K L) : ℤ) * _ = _
  rw [fieldDegree_algebraMap]
  rfl

/-- The extension of X to L, with its L-structure map. -/
abbrev extended := pullback p (toBase K L)
abbrev structureMap : extended L p ⟶ Spec (.of L) := pullback.snd _ _
abbrev projection : extended L p ⟶ X := pullback.fst _ _

theorem projection_finite [Module.Finite K L] : IsFinite (projection L p) := by
  haveI : IsFinite (toBase K L) := finite_over_base
  unfold projection
  infer_instance

variable [LocallyOfFiniteType p]

/-- Pull a field-valued point back along Spec L → Spec K. The tensor
product can have nilpotents and more than one closed point. -/
def tensorPoint [Algebra K F] (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) :
    Spec (.of (L ⊗[K] F)) ⟶ extended L p :=
  let i := (Algebra.TensorProduct.includeRight : F →ₐ[K] L ⊗[K] F).toRingHom
  pullback.lift (Spec.map (CommRingCat.ofHom i) ≫ x) (toBase L (L ⊗[K] F)) (by
    rw [Category.assoc, hx]
    unfold toBase
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    change Algebra.TensorProduct.includeRight (algebraMap K F a) =
      algebraMap L (L ⊗[K] F) (algebraMap K L a)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply])

def extendedPoint [Algebra K F] [Module.Finite K F]
    (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) : ZeroCycle (extended L p) :=
  ofFiniteScheme (structureMap L p) (tensorPoint L p x hx) (pullback.lift_snd _ _ _)

theorem degree_extendedPoint [Algebra K F] [Module.Finite K F]
    (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) :
    degree (structureMap L p) (extendedPoint L p x hx) = Module.finrank K F := by
  unfold extendedPoint
  rw [degree_ofFiniteScheme, Module.finrank_baseChange]

section Transfer

variable [Module.Finite K L]

/-- Transfer to the ground field is pushforward along the finite projection. -/
def norm : ZeroCycle (extended L p) →+ ZeroCycle X :=
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := projection_finite L p
  push (projection L p)

theorem degree_norm (z : ZeroCycle (extended L p)) :
    degree p (norm L p z) = Module.finrank K L • degree (structureMap L p) z := by
  letI := projection_finite L p
  unfold norm
  rw [degree_push, projection, pullback.condition, degree_restrictScalars]

theorem norm_extendedPoint [Algebra K F] [Module.Finite K F]
    [JacobsonSpace X] (x : Spec (.of F) ⟶ X) [LocallyOfFiniteType x]
    (hx : x ≫ p = toBase K F) :
    norm L p (extendedPoint L p x hx) = Module.finrank K L • ofFieldPoint x := by
  let i := (Algebra.TensorProduct.includeRight : F →ₐ[K] L ⊗[K] F).toRingHom
  let f := Spec.map (CommRingCat.ofHom i)
  let t := tensorPoint L p x hx
  have ht : t ≫ structureMap L p = toBase L (L ⊗[K] F) := pullback.lift_snd _ _ _
  haveI := finite_source_ft _ t ht
  haveI := projection_finite L p
  have htx : t ≫ projection L p = f ≫ x := pullback.lift_fst _ _ _
  haveI : LocallyOfFiniteType (f ≫ x) := htx ▸ inferInstanceAs (LocallyOfFiniteType (t ≫ _))
  haveI := locallyOfFiniteType_of_comp f x
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L p)
  letI := IsArtinianRing.of_finite L (L ⊗[K] F)
  let z := fundamental (L ⊗[K] F)
  let d := degree (𝟙 (Spec (.of F))) (push f z)
  have he : norm L p (extendedPoint L p x hx) = d • ofFieldPoint x := by
    change push (projection L p) (push t z) = _
    have hp : push (t ≫ projection L p) = push (f ≫ x) := by
      congr 1
    rw [← push_comp, hp, push_comp, eq_spec (push f z), map_zsmul]
    rfl
  have h := degree_norm L p (extendedPoint L p x hx)
  rw [he, map_zsmul, degree_extendedPoint, degree_ofFieldPoint, hx, toBase, Spec.preimage_map] at h
  change d • (fieldDegree (algebraMap K F) : ℤ) = _ at h
  rw [fieldDegree_algebraMap, zsmul_eq_mul, Int.cast_id, nsmul_eq_mul] at h
  have hd := mul_right_cancel₀ (Int.natCast_pos.mpr (Module.finrank_pos (R := K) (M := F))).ne' h
  rw [he, hd, Nat.cast_smul_eq_nsmul]

end Transfer

omit [LocallyOfFiniteType p] in
theorem residue_over_base (x : ClosedPoint X) :
    letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
    X.fromSpecResidueField x.val ≫ p = toBase K (X.residueField x.val) :=
  (Spec.map_preimage _).symm

/-- Scalar extension on zero-cycles uses the actual finite fibre over each
closed point. No separability assumption is needed. -/
def baseChange : ZeroCycle X →+ ZeroCycle (extended L p) :=
  FreeAbelianGroup.lift fun x =>
    letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
    letI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
    extendedPoint (F := X.residueField x.val) L p (X.fromSpecResidueField x.val) (residue_over_base p x)

theorem degree_baseChange (z : ZeroCycle X) :
    degree (structureMap L p) (baseChange L p z) = degree p z := by
  suffices (degree (structureMap L p)).comp (baseChange L p) = degree p from
    DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
  letI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
  rw [AddMonoidHom.comp_apply, baseChange, FreeAbelianGroup.lift_apply_of]
  exact degree_extendedPoint (F := X.residueField x.val) L p _ (residue_over_base p x)

theorem norm_baseChange [Module.Finite K L] (z : ZeroCycle X) :
    norm L p (baseChange L p z) = Module.finrank K L • z := by
  suffices (norm L p).comp (baseChange L p) =
      Module.finrank K L • AddMonoidHom.id (ZeroCycle X) from DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
  letI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
  haveI : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  rw [AddMonoidHom.comp_apply, baseChange, FreeAbelianGroup.lift_apply_of]
  exact (norm_extendedPoint (F := X.residueField x.val) L p _ (residue_over_base p x)).trans
    (congrArg (fun z => Module.finrank K L • z) (of_residue_point p x))

end ZeroCycle
end ConjectureE
