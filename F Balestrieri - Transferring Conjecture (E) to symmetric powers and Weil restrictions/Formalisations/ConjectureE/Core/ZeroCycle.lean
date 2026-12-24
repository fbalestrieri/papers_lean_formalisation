import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Closed points, zero-cycles and degree

The structure morphism defines the scalar action on a residue field.
Pushforward of cycles works for morphisms sending closed points to
closed points.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section

namespace ConjectureE

universe u

variable {K L F : Type u} [Field K] [Field L] [Field F]
variable {X Y Z : Scheme.{u}}

/-- Extension degree, keeping the field homomorphism explicit. -/
def fieldDegree (i : K →+* L) : ℕ :=
  letI := i.toAlgebra
  Module.finrank K L

theorem fieldDegree_comp (j : L →+* F) (i : K →+* L) :
    fieldDegree (j.comp i) = fieldDegree i * fieldDegree j := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (j.comp i).toAlgebra
  letI : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq' rfl
  exact (Module.finrank_mul_finrank K L F).symm

theorem fieldDegree_eq_one (i : K →+* L) (hi : Function.Bijective i) :
    fieldDegree i = 1 := by
  letI := i.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hi

@[simp] theorem fieldDegree_id : fieldDegree (RingHom.id K) = 1 :=
  fieldDegree_eq_one _ Function.bijective_id

abbrev ClosedPoint (X : Scheme.{u}) := ↥(closedPoints X)
abbrev ZeroCycle (X : Scheme.{u}) := FreeAbelianGroup (ClosedPoint X)

/-- The map from the ground field to the residue field at x. -/
def residueMap (p : X ⟶ Spec (.of K)) (x : X) : K →+* X.residueField x :=
  (Spec.preimage (X.fromSpecResidueField x ≫ p)).hom

theorem residueMap_finite (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (x : ClosedPoint X) : (residueMap p x.val).Finite := by
  haveI : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  apply (IsFinite.SpecMap_iff (Spec.preimage (X.fromSpecResidueField x.val ≫ p))).mp
  rw [Spec.map_preimage, isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
  infer_instance

theorem residueMap_comp (p : Y ⟶ Spec (.of K)) (f : X ⟶ Y) (x : X) :
    residueMap (f ≫ p) x = (f.residueFieldMap x).hom.comp (residueMap p (f x)) := by
  unfold residueMap
  rw [← Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField,
    Category.assoc, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp]

namespace ZeroCycle

def point (x : ClosedPoint X) : ZeroCycle X := FreeAbelianGroup.of x

def degree (p : X ⟶ Spec (.of K)) : ZeroCycle X →+ ℤ :=
  FreeAbelianGroup.lift fun x => (fieldDegree (residueMap p x.val) : ℤ)

@[simp] theorem degree_point (p : X ⟶ Spec (.of K)) (x : ClosedPoint X) :
    degree p (point x) = fieldDegree (residueMap p x.val) :=
  FreeAbelianGroup.lift_apply_of _ x

theorem degree_point_pos (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (x : ClosedPoint X) :
    0 < degree p (point x) := by
  letI := (residueMap p x.val).toAlgebra
  haveI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
  rw [degree_point, Int.natCast_pos]
  exact Module.finrank_pos

/-- Pushforward weighted by residue-field degrees. Schemes of finite
type over fields have Jacobson underlying spaces. -/
def push (f : X ⟶ Y) [LocallyOfFiniteType f] [JacobsonSpace Y] : ZeroCycle X →+ ZeroCycle Y :=
  FreeAbelianGroup.lift fun x =>
    fieldDegree (f.residueFieldMap x.val).hom •
      point ⟨f x.val, f.closePoints_subset_preimage_closedPoints x.property⟩

@[simp] theorem push_point (f : X ⟶ Y) [LocallyOfFiniteType f] [JacobsonSpace Y]
    (x : ClosedPoint X) :
    push f (point x) = fieldDegree (f.residueFieldMap x.val).hom •
      point ⟨f x.val, f.closePoints_subset_preimage_closedPoints x.property⟩ :=
  FreeAbelianGroup.lift_apply_of _ x

theorem degree_push (p : Y ⟶ Spec (.of K)) (f : X ⟶ Y) [LocallyOfFiniteType f]
    [JacobsonSpace Y] (z : ZeroCycle X) : degree p (push f z) = degree (f ≫ p) z := by
  suffices (degree p).comp (push f) = degree (f ≫ p) from DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  change degree p (push f (point x)) = degree (f ≫ p) (point x)
  rw [push_point, map_nsmul, degree_point, degree_point, residueMap_comp,
    fieldDegree_comp, Nat.cast_mul, nsmul_eq_mul, mul_comm]

@[simp] theorem push_id [JacobsonSpace X] (z : ZeroCycle X) : push (𝟙 X) z = z := by
  suffices push (𝟙 X) = AddMonoidHom.id _ from DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  change push (𝟙 X) (point x) = point x
  rw [push_point, Scheme.residueFieldMap_id]
  erw [fieldDegree_id, one_smul]
  rfl

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [JacobsonSpace Y] [JacobsonSpace Z] (z : ZeroCycle X) :
    push (f ≫ g) z = push g (push f z) := by
  suffices push (f ≫ g) = (push g).comp (push f) from DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  change push (f ≫ g) (point x) = push g (push f (point x))
  rw [push_point, push_point, map_nsmul, push_point, Scheme.residueFieldMap_comp]
  erw [fieldDegree_comp (f.residueFieldMap x.val).hom (g.residueFieldMap (f x.val)).hom,
    mul_comm, mul_smul]
  rfl

/-- The fundamental cycle of the spectrum of a field. -/
def specPoint (K : Type u) [Field K] : ClosedPoint (Spec (.of K)) :=
  ⟨default, isClosed_singleton⟩

@[simp] theorem spec_degree (K : Type u) [Field K] :
    degree (𝟙 (Spec (.of K))) (point (specPoint K)) = 1 := by
  let x := (specPoint K).val
  let f := (Spec (.of K)).fromSpecResidueField x
  haveI : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp (specPoint K).property
  haveI : Surjective f := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  haveI : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  haveI : IsIso (Spec.preimage f) :=
    ⟨Spec.preimage (inv f), by rw [← Spec.preimage_comp, IsIso.inv_hom_id, Spec.preimage_id],
      by rw [← Spec.preimage_comp, IsIso.hom_inv_id, Spec.preimage_id]⟩
  rw [degree_point, residueMap, Category.comp_id]
  have hb : Function.Bijective (Spec.preimage f).hom :=
    ConcreteCategory.bijective_of_isIso (Spec.preimage f)
  rw [fieldDegree_eq_one _ hb, Nat.cast_one]

/-- Cycle attached to a field-valued point, with its residue multiplicity. -/
def ofFieldPoint (x : Spec (.of L) ⟶ X) [LocallyOfFiniteType x] [JacobsonSpace X] :
    ZeroCycle X :=
  push x (point (specPoint L))

theorem degree_ofFieldPoint (p : X ⟶ Spec (.of K)) (x : Spec (.of L) ⟶ X)
    [LocallyOfFiniteType x] [JacobsonSpace X] :
    degree p (ofFieldPoint x) = fieldDegree (Spec.preimage (x ≫ p)).hom := by
  have h := spec_degree L
  rw [degree_point, residueMap, Category.comp_id] at h
  rw [ofFieldPoint, degree_push, degree_point, residueMap, Spec.preimage_comp,
    CommRingCat.hom_comp, fieldDegree_comp, Nat.cast_mul, h, mul_one]

theorem degree_of_rational_point (p : X ⟶ Spec (.of K)) (x : Spec (.of K) ⟶ X)
    [LocallyOfFiniteType x] [JacobsonSpace X] (hx : x ≫ p = 𝟙 _) :
    degree p (ofFieldPoint x) = 1 := by
  rw [degree_ofFieldPoint, hx, Spec.preimage_id, CommRingCat.hom_id, fieldDegree_id, Nat.cast_one]

theorem push_ofFieldPoint (f : X ⟶ Y) [LocallyOfFiniteType f] [JacobsonSpace X] [JacobsonSpace Y]
    (x : Spec (.of L) ⟶ X) [LocallyOfFiniteType x] :
    push f (ofFieldPoint x) = ofFieldPoint (x ≫ f) :=
  (push_comp x f _).symm

/-- The residue field point recovers its generator with multiplicity one. -/
theorem of_residue_point (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [JacobsonSpace X]
    (x : ClosedPoint X) :
    let f : Spec (.of (X.residueField x.val)) ⟶ X := X.fromSpecResidueField x.val
    letI : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp x.property
    ofFieldPoint f = point x := by
  intro f
  haveI : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp x.property
  let n := fieldDegree (f.residueFieldMap (specPoint (X.residueField x.val)).val).hom
  have he : ofFieldPoint f = n • point x := by
    rw [ofFieldPoint, push_point]
    exact congrArg (fun y => n • point y) (Subtype.ext (Scheme.fromSpecResidueField_apply _ _))
  have hd := degree_ofFieldPoint p f
  change degree p (ofFieldPoint f) = degree p (point x) at hd
  rw [he, map_nsmul, nsmul_eq_mul] at hd
  have hn := mul_right_cancel₀ (degree_point_pos p x).ne' (hd.trans (one_mul _).symm)
  have hn' : n = 1 := by exact_mod_cast hn
  rw [he, hn', one_smul]

end ZeroCycle

end ConjectureE
