import ConjectureE.Core.NormPush
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From points over finite extensions to zero-cycles

A field-valued point gives a rational section after scalar extension.
The norm of its section cycle recovers the original point with its
residue-field multiplicity. Compatibility with rational equivalence
induces the transfer on Chow groups.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ConjectureE

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsProper p] [IsProper q]
  (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)

namespace ZeroCycle

variable {F E : Type u} [Field F] [Field E] [Algebra K F] [Algebra K E]
  [Module.Finite K F] [Module.Finite K E]

/-- Class before rational equivalence of a point with specified finite
field of definition. -/
def fieldCycle (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) : ZeroCycle X :=
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := finite_source_ft p x hx
  ofFieldPoint x

theorem degree_fieldCycle (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) :
    degree p (fieldCycle p x hx) = Module.finrank K F := by
  letI := finite_source_ft p x hx
  unfold fieldCycle
  rw [degree_ofFieldPoint, hx, toBase, Spec.preimage_map]
  exact congrArg Nat.cast (fieldDegree_algebraMap K F)

theorem push_fieldCycle [JacobsonSpace Y] (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) :
    push f (fieldCycle p x hx) =
      fieldCycle q (x ≫ f) (by rw [Category.assoc, hf, hx]) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := finite_source_ft p x hx
  exact push_ofFieldPoint f x

omit [Module.Finite K F] [Module.Finite K E] in
theorem spec_equiv (e : F ≃ₐ[K] E) :
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ toBase K F = toBase K E := by
  unfold toBase
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact e.commutes a

theorem fieldCycle_equiv (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F)
    (e : F ≃ₐ[K] E) :
    fieldCycle p (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ x)
      (by rw [Category.assoc, hx, spec_equiv]) = fieldCycle p x hx := by
  let i := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  letI := finite_source_ft (toBase K F) i (spec_equiv e)
  letI := finite_source_ft p x hx
  letI := LocallyOfFiniteType.jacobsonSpace p
  change ofFieldPoint (i ≫ x) = ofFieldPoint x
  rw [← push_ofFieldPoint, eq_spec (ofFieldPoint i),
    degree_ofFieldPoint, Category.comp_id]
  have h : fieldDegree (Spec.preimage i).hom = 1 := by
    unfold i
    rw [Spec.preimage_map]
    exact fieldDegree_eq_one _ e.bijective
  rw [h, Nat.cast_one, one_smul]
  rfl

theorem fieldCycle_residue (x : ClosedPoint X) :
    letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
    letI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
    fieldCycle (F := X.residueField x.val) p (X.fromSpecResidueField x.val)
      (residue_over_base p x) = point x := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  exact of_residue_point p x

@[simp] theorem toBase_self (K : Type u) [Field K] : toBase K K = 𝟙 _ := by
  exact Spec.map_id _

/-- Rational sections as cycles, no point-lifting assumptions. -/
def sectionCycle (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) : ZeroCycle X :=
  fieldCycle p x (by rw [hx, toBase_self])

theorem degree_sectionCycle (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) :
    degree p (sectionCycle p x hx) = 1 := by
  rw [sectionCycle, degree_fieldCycle, Module.finrank_self, Nat.cast_one]

/-- The tautological section over the field of definition. -/
def liftPoint (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) :
    Spec (.of F) ⟶ extended F p := pullback.lift x (𝟙 _) (by rw [hx, Category.id_comp])

theorem norm_liftPoint (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase K F) :
    norm F p (sectionCycle (structureMap F p) (liftPoint p x hx) (pullback.lift_snd _ _ _)) =
      fieldCycle p x hx := by
  letI := projection_finite F p
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap F p)
  let y := liftPoint p x hx
  haveI := finite_source_ft (structureMap F p) y
    (by rw [toBase_self]; exact pullback.lift_snd _ _ _)
  letI := finite_source_ft p x hx
  change push (projection F p) (ofFieldPoint y) = ofFieldPoint x
  rw [push_ofFieldPoint]
  have h : y ≫ projection F p = x := pullback.lift_fst _ _ _
  congr 1

theorem section_over_extension (w : Spec (.of K) ⟶ X) (hw : w ≫ p = 𝟙 _) :
    fieldCycle p (toBase K F ≫ w) (by rw [Category.assoc, hw, Category.comp_id]) =
      Module.finrank K F • sectionCycle p w hw := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := finite_source_ft p w (by rw [hw, toBase_self])
  haveI : IsFinite (toBase K F) := finite_over_base
  change ofFieldPoint (toBase K F ≫ w) = Module.finrank K F • ofFieldPoint w
  rw [← push_ofFieldPoint, eq_spec (ofFieldPoint (toBase K F)), degree_ofFieldPoint,
    Category.comp_id, toBase, Spec.preimage_map]
  have h : fieldDegree (CommRingCat.ofHom (algebraMap K F)).hom = Module.finrank K F :=
    fieldDegree_algebraMap K F
  rw [h, Nat.cast_smul_eq_nsmul, map_nsmul]
  rfl

end ZeroCycle

namespace CH0

open ZeroCycle

theorem degree_formula {G : Type*} [AddCommGroup G] (φ : CH0 p →+ G) (b : G)
    (points : ∀ x : ClosedPoint X, φ (mk p (point x)) = ZeroCycle.degree p (point x) • b)
    (a : CH0 p) : φ a = degree p a • b := by
  obtain ⟨z, rfl⟩ := mk_surjective p a
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, zero_smul]
  | of x => exact points x
  | neg x hx => rw [map_neg, map_neg, map_neg, neg_smul, hx]
  | add x y hx hy => rw [map_add, map_add, map_add, add_smul, hx, hy]

/-- The norm takes rational equivalences to zero in the Chow group. -/
def NormDescends (F : Type u) [Field F] [Algebra K F] [Module.Finite K F] : Prop :=
  relations (structureMap F q) ≤ ((mk q).comp (norm F q)).ker

def transfer (F : Type u) [Field F] [Algebra K F] [Module.Finite K F]
    (desc : NormDescends q F) : CH0 (structureMap F q) →+ CH0 q :=
  QuotientAddGroup.lift _ ((mk q).comp (norm F q)) desc

/-- Lift a field-valued point to a rational point on the scalar extension. -/
def upstairs {F : Type u} [Field F] [Algebra K F]
    (x : Spec (.of F) ⟶ Y) (hx : x ≫ q = toBase K F) : CH0 (structureMap F q) :=
  mk _ (sectionCycle _ (liftPoint q x hx) (pullback.lift_snd _ _ _))

theorem transfer_upstairs {F : Type u} [Field F] [Algebra K F] [Module.Finite K F]
    (desc : NormDescends q F) (x : Spec (.of F) ⟶ Y) (hx : x ≫ q = toBase K F) :
    transfer q F desc (upstairs q x hx) = mk q (fieldCycle q x hx) :=
  congrArg (mk q) (norm_liftPoint q x hx)

end CH0
end ConjectureE
