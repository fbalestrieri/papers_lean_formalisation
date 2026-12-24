import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Actual zero-cycles of a scheme

Closed points are the closed singletons of the underlying scheme. Proper
pushforward uses the residue-field map of the given scheme morphism. The
global degree uses its structure map to the spectrum of the ground field.
-/

open CategoryTheory AlgebraicGeometry

namespace ConjectureEGeometry.ZeroCycles

universe u
noncomputable section

abbrev ClosedPoint (X : Scheme.{u}) := ↥(closedPoints X)
abbrev Cycle (X : Scheme.{u}) := FreeAbelianGroup (ClosedPoint X)

def point {X : Scheme.{u}} (x : ClosedPoint X) : Cycle X := FreeAbelianGroup.of x

/-- The extension degree, using precisely the scalar structure induced by φ. -/
def fieldDegree {K L : Type u} [Field K] [Field L] (φ : K →+* L) : ℕ :=
  letI := φ.toAlgebra
  Module.finrank K L

lemma fieldDegree_pos {K L : Type u} [Field K] [Field L] (φ : K →+* L) (hφ : φ.Finite) :
    0 < fieldDegree φ := by
  letI := φ.toAlgebra
  letI : Module.Finite K L := hφ
  exact Module.finrank_pos

lemma fieldDegree_comp {K L M : Type u} [Field K] [Field L] [Field M]
    (φ : K →+* L) (ψ : L →+* M) :
    fieldDegree (ψ.comp φ) = fieldDegree φ * fieldDegree ψ := by
  letI := φ.toAlgebra
  letI := ψ.toAlgebra
  letI := (ψ.comp φ).toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.finrank_mul_finrank K L M).symm

lemma fieldDegree_id (K : Type u) [Field K] : fieldDegree (RingHom.id K) = 1 :=
  Module.finrank_self K

lemma fieldDegree_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L] :
    fieldDegree (algebraMap K L) = Module.finrank K L := by
  let F (A : Algebra K L) := @Module.finrank K L _ _ A.toModule
  exact congrArg F (toAlgebra_algebraMap (R := K) (S := L))

variable {X Y Z : Scheme.{u}}

/-- At every closed source point a locally finite-type morphism has a
finite extension of residue fields, whether or not its image is closed. -/
theorem residueFieldMap_finite (f : X ⟶ Y) [LocallyOfFiniteType f] (x : ClosedPoint X) :
    (f.residueFieldMap x.1).hom.Finite := by
  haveI := isClosed_singleton_iff_isClosedImmersion.mp x.2
  haveI : LocallyOfFiniteType (Spec.map (f.residueFieldMap x.1) ≫ Y.fromSpecResidueField _) := by
    rw [f.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  haveI := locallyOfFiniteType_of_comp (Spec.map (f.residueFieldMap x.1)) (Y.fromSpecResidueField _)
  exact (IsFinite.SpecMap_iff _).1 (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance)

/-- A proper morphism takes closed points to closed points. -/
def imagePoint (f : X ⟶ Y) [IsProper f] (x : ClosedPoint X) : ClosedPoint Y :=
  ⟨f x.1, by simpa only [Set.image_singleton] using f.isClosedMap {x.1} x.2⟩

/-- The coefficient of [f(x)] in f_*[x]. -/
def multiplicity (f : X ⟶ Y) (x : ClosedPoint X) : ℕ := fieldDegree (f.residueFieldMap x.1).hom

lemma multiplicity_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] (x : ClosedPoint X) :
    multiplicity (f ≫ g) x = multiplicity g (imagePoint f x) * multiplicity f x := by
  unfold multiplicity
  rw [Scheme.residueFieldMap_comp]
  exact fieldDegree_comp _ _

/-- Extend [x] ↦ [κ(x):κ(f(x))] [f(x)] by additivity. -/
def pushforward (f : X ⟶ Y) [IsProper f] : Cycle X →+ Cycle Y :=
  FreeAbelianGroup.lift fun x => multiplicity f x • point (imagePoint f x)

@[simp] theorem pushforward_point (f : X ⟶ Y) [IsProper f] (x : ClosedPoint X) :
    pushforward f (point x) = multiplicity f x • point (imagePoint f x) :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] theorem pushforward_id : pushforward (𝟙 X) = AddMonoidHom.id _ := by
  apply FreeAbelianGroup.lift_ext
  intro x
  change pushforward (𝟙 X) (point x) = point x
  rw [pushforward_point]
  have h : multiplicity (𝟙 X) x = 1 := by
    unfold multiplicity
    rw [Scheme.residueFieldMap_id]
    exact fieldDegree_id _
  rw [h, one_smul]
  rfl

theorem pushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] :
    pushforward (f ≫ g) = (pushforward g).comp (pushforward f) := by
  apply FreeAbelianGroup.lift_ext
  intro x
  change pushforward (f ≫ g) (point x) = pushforward g (pushforward f (point x))
  simp only [pushforward_point, map_nsmul, smul_smul, multiplicity_comp]
  rw [Nat.mul_comm]
  rfl

variable {K : Type u} [Field K]

/-- The actual k-algebra map k → κ(x). -/
def baseFieldMap (p : X ⟶ Spec (.of K)) (x : ClosedPoint X) : CommRingCat.of K ⟶ X.residueField x.1 :=
  Spec.preimage (X.fromSpecResidueField x.1 ≫ p)

lemma baseFieldMap_finite (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (x : ClosedPoint X) :
    (baseFieldMap p x).hom.Finite := by
  apply (IsFinite.SpecMap_iff _).1
  rw [baseFieldMap, Spec.map_preimage]
  haveI := isClosed_singleton_iff_isClosedImmersion.mp x.2
  exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance

/-- degₖ([x]) = [κ(x):k]. -/
def pointDegree (p : X ⟶ Spec (.of K)) (x : ClosedPoint X) : ℕ := fieldDegree (baseFieldMap p x).hom

lemma pointDegree_pos (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (x : ClosedPoint X) :
    0 < pointDegree p x := fieldDegree_pos _ (baseFieldMap_finite p x)

def degree (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] : Cycle X →+ ℤ :=
  FreeAbelianGroup.lift fun x => (pointDegree p x : ℤ)

@[simp] theorem degree_point (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (x : ClosedPoint X) :
    degree p (point x) = pointDegree p x := FreeAbelianGroup.lift_apply_of _ _

lemma baseFieldMap_comp (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (.of K)) (x : ClosedPoint X) :
    baseFieldMap (f ≫ p) x = baseFieldMap p (imagePoint f x) ≫ f.residueFieldMap x.1 := by
  apply Spec.map_injective
  rw [Spec.map_comp, baseFieldMap, baseFieldMap, Spec.map_preimage, Spec.map_preimage]
  exact (f.SpecMap_residueFieldMap_fromSpecResidueField_assoc x.1 p).symm

theorem pointDegree_comp (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (.of K)) (x : ClosedPoint X) :
    pointDegree (f ≫ p) x = pointDegree p (imagePoint f x) * multiplicity f x := by
  unfold pointDegree
  rw [baseFieldMap_comp]
  exact fieldDegree_comp _ _

/-- Proper pushforward preserves the absolute degree over the ground field. -/
theorem degree_pushforward (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p] :
    (degree p).comp (pushforward f) = degree (f ≫ p) := by
  apply FreeAbelianGroup.lift_ext
  intro x
  change degree p (pushforward f (point x)) = degree (f ≫ p) (point x)
  simp only [pushforward_point, map_nsmul, degree_point, pointDegree_comp, nsmul_eq_mul, Nat.cast_mul]
  exact mul_comm _ _

/-- The closed point underlying a k-rational point of a locally finite-type k-scheme. -/
def rationalClosedPoint (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) : ClosedPoint X := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  haveI : LocallyOfFiniteType (s ≫ p) := by rw [hs]; infer_instance
  haveI := locallyOfFiniteType_of_comp s p
  exact ⟨s (IsLocalRing.closedPoint K), s.closePoints_subset_preimage_closedPoints
    (IsLocalRing.isClosed_singleton_closedPoint K)⟩

theorem rationalPoint_degree (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    degree p (point (rationalClosedPoint p s hs)) = 1 := by
  let x := rationalClosedPoint p s hs
  let φ := baseFieldMap p x
  let ψ := Scheme.descResidueField (K := K) (X := X) (x := s (IsLocalRing.closedPoint K))
    (Scheme.stalkClosedPointTo s)
  have h : φ ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id]
    change Spec.map ψ ≫ Spec.map (Spec.preimage (X.fromSpecResidueField x.1 ≫ p)) = _
    rw [Spec.map_preimage, ← Category.assoc]
    exact (congrArg (· ≫ p) (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X s)).trans hs
  have hinv (a : K) : ψ (φ a) = a := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) a
  letI := φ.hom.toAlgebra
  have hdeg : fieldDegree φ.hom = 1 :=
    Module.finrank_of_bijective_algebraMap ⟨φ.hom.injective, fun a => ⟨ψ a, ψ.hom.injective (hinv (ψ a))⟩⟩
  rw [degree_point]
  exact_mod_cast hdeg

section FiniteExtension

open CategoryTheory.Limits

variable (L : Type u) [Field L] [Algebra K L] [Module.Finite K L]

def fieldExtensionMap : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

instance : IsFinite (fieldExtensionMap (K := K) L) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr inferInstance)

variable (p : X ⟶ Spec (.of K))

def scalarExtension := pullback p (fieldExtensionMap L)

def extensionProjection : scalarExtension L p ⟶ X :=
  pullback.fst p (fieldExtensionMap L)

instance : IsFinite (extensionProjection L p) :=
  inferInstanceAs (IsFinite (pullback.fst p (fieldExtensionMap L)))

def extensionStructure : scalarExtension L p ⟶ Spec (.of L) :=
  pullback.snd p (fieldExtensionMap L)

instance [LocallyOfFiniteType p] : LocallyOfFiniteType (extensionStructure L p) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd p (fieldExtensionMap L)))

def norm : Cycle (scalarExtension L p) →+ Cycle X := pushforward (extensionProjection L p)

theorem degree_norm [LocallyOfFiniteType p] (z : Cycle (scalarExtension L p)) :
    degree p (norm L p z) = (Module.finrank K L : ℤ) * degree (extensionStructure L p) z := by
  have hbase (x : ClosedPoint (scalarExtension L p)) :
      baseFieldMap (extensionProjection L p ≫ p) x =
        CommRingCat.ofHom (algebraMap K L) ≫ baseFieldMap (extensionStructure L p) x := by
    apply Spec.map_injective
    simp only [baseFieldMap, Spec.map_preimage, Spec.map_comp, Category.assoc]
    exact congrArg ((scalarExtension L p).fromSpecResidueField x.1 ≫ ·) pullback.condition
  have hpoint (x : ClosedPoint (scalarExtension L p)) :
      pointDegree (extensionProjection L p ≫ p) x =
        Module.finrank K L * pointDegree (extensionStructure L p) x := by
    unfold pointDegree
    rw [hbase]
    simpa only [fieldDegree_algebraMap] using
      fieldDegree_comp (algebraMap K L) (baseFieldMap (extensionStructure L p) x).hom
  change ((degree p).comp (pushforward (extensionProjection L p))) z = _
  rw [degree_pushforward]
  have h : degree (extensionProjection L p ≫ p) =
      (Module.finrank K L) • degree (extensionStructure L p) := by
    apply FreeAbelianGroup.lift_ext
    intro x
    change degree _ (point x) = Module.finrank K L • degree _ (point x)
    rw [degree_point, degree_point, hpoint, Nat.cast_mul, nsmul_eq_mul]
  rw [h, AddMonoidHom.nsmul_apply, nsmul_eq_mul]

end FiniteExtension

end
end ConjectureEGeometry.ZeroCycles
