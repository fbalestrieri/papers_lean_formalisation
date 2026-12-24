import ConjectureE.Core.FundamentalCycle

/-!
# Finite families of zero-cycles

Construct the fibres by tensor product over the polynomial ring, then take
their fundamental cycles including lengths. On a proper scheme we use the
finite-family presentation of the group of zero-cycles modulo rational
equivalence. In particular we do not impose equality of degrees as a relation.
-/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Polynomial
noncomputable section

namespace ConjectureE

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

namespace ZeroCycle

section FiniteScheme

variable (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
variable {A : Type u} [CommRing A] [Algebra K A] [Module.Finite K A]

theorem finite_over_base : AlgebraicGeometry.IsFinite (toBase K A) :=
  (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

omit [LocallyOfFiniteType p] in
theorem finite_source_ft (g : Spec (.of A) ⟶ X) (hg : g ≫ p = toBase K A) :
    LocallyOfFiniteType g := by
  haveI : AlgebraicGeometry.IsFinite (g ≫ p) := hg.symm ▸ finite_over_base
  exact locallyOfFiniteType_of_comp g p

/-- Send the fundamental cycle of a finite K-scheme to X. -/
def ofFiniteScheme (g : Spec (.of A) ⟶ X) (hg : g ≫ p = toBase K A) : ZeroCycle X :=
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := IsArtinianRing.of_finite K A
  letI := finite_source_ft p g hg
  push g (fundamental A)

theorem degree_ofFiniteScheme (g : Spec (.of A) ⟶ X) (hg : g ≫ p = toBase K A) :
    degree p (ofFiniteScheme p g hg) = Module.finrank K A := by
  letI := IsArtinianRing.of_finite K A
  unfold ofFiniteScheme
  rw [degree_push, hg, degree_fundamental]

theorem push_ofFiniteScheme (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType q]
    [JacobsonSpace Y] (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)
    (g : Spec (.of A) ⟶ X) (hg : g ≫ p = toBase K A) :
    push f (ofFiniteScheme p g hg) =
      ofFiniteScheme q (g ≫ f) (by rw [Category.assoc, hf, hg]) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := finite_source_ft p g hg
  letI := IsArtinianRing.of_finite K A
  exact (push_comp g f (fundamental A)).symm

end FiniteScheme
end ZeroCycle

namespace Family

variable (K A : Type u) [Field K] [CommRing A] [Algebra K[X] A]

/-- View the total space of a family over the affine line as a K-scheme. -/
def base : Spec (.of A) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] A)) ≫ ZeroCycle.toBase K K[X]

theorem fiber_over_base (t : K) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[K[X]] K ⊗[K[X]] A).toRingHom) ≫
      base K A = ZeroCycle.toBase K (K ⊗[K[X]] A) := by
  letI := (Polynomial.evalRingHom t).toAlgebra
  unfold base ZeroCycle.toBase
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change Algebra.TensorProduct.includeRight
    (algebraMap K[X] A ((algebraMap K K[X]) x)) = algebraMap K (K ⊗[K[X]] A) x
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K[X] K (K ⊗[K[X]] A)]
  change algebraMap K (K ⊗[K[X]] A) (Polynomial.eval t (Polynomial.C x)) = _
  rw [Polynomial.eval_C]

variable {K A}
variable (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
variable [Module.Finite K[X] A] (g : Spec (.of A) ⟶ X) (hg : g ≫ p = base K A)

/-- Base change along evaluation at t and take the pushforward of the
fundamental cycle, retaining all multiplicities. -/
def fiber (t : K) : ZeroCycle X :=
  letI := (Polynomial.evalRingHom t).toAlgebra
  let i := (Algebra.TensorProduct.includeRight : A →ₐ[K[X]] K ⊗[K[X]] A).toRingHom
  ZeroCycle.ofFiniteScheme p (Spec.map (CommRingCat.ofHom i) ≫ g)
    (by rw [Category.assoc, hg]; exact fiber_over_base K A t)

theorem degree_fiber [Module.Free K[X] A] (t : K) :
    ZeroCycle.degree p (fiber p g hg t) = Module.finrank K[X] A := by
  letI := (Polynomial.evalRingHom t).toAlgebra
  unfold fiber
  rw [ZeroCycle.degree_ofFiniteScheme, Module.finrank_baseChange]

theorem push_fiber (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType q] [JacobsonSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p) (t : K) :
    ZeroCycle.push f (fiber p g hg t) =
      fiber q (g ≫ f) (by rw [Category.assoc, hf, hg]) t := by
  unfold fiber
  rw [ZeroCycle.push_ofFiniteScheme p q f hf]
  dsimp only
  congr 1

end Family

variable (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]

/-- A generator of rational equivalence in the finite-family presentation
for proper schemes. The two fibres come from one finite free family over
the affine line. Their maps to X are restrictions of a single morphism. -/
inductive FiberDifference : ZeroCycle X → Prop where
  | mk (A : Type u) [CommRing A] [IsDomain A] [Algebra K[X] A]
      [Module.Finite K[X] A] [Module.Free K[X] A]
      (g : Spec (.of A) ⟶ X) (hg : g ≫ p = Family.base K A) :
      FiberDifference (Family.fiber p g hg 0 - Family.fiber p g hg 1)

def relations : AddSubgroup (ZeroCycle X) :=
  AddSubgroup.closure {z | FiberDifference p z}

theorem relations_le_ker_degree : relations p ≤ (ZeroCycle.degree p).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change FiberDifference p z at hz
  cases hz with
  | mk A g hg =>
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Family.degree_fiber,
      Family.degree_fiber, sub_self]

theorem push_relations (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType q] [JacobsonSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p) :
    relations p ≤ (relations q).comap (ZeroCycle.push f) := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change FiberDifference p z at hz
  cases hz with
  | mk A g hg =>
    rw [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, Family.push_fiber p g hg q f hf,
      Family.push_fiber p g hg q f hf]
    exact AddSubgroup.subset_closure (FiberDifference.mk (p := q) A (g ≫ f)
      (by rw [Category.assoc, hf, hg]))

/-- The finite-correspondence quotient. We use this presentation of CH₀
only on proper schemes. Its comparison with the principal-divisor presentation
for proper schemes is a separate theorem, not assumed in the proofs here. -/
abbrev FamilyQuotient := ZeroCycle X ⧸ relations p

/-- Zero-cycles on a proper scheme modulo finite-family relations. -/
abbrev CH0 (q : X ⟶ Spec (.of K)) [IsProper q] := FamilyQuotient q

namespace CH0

variable (s : X ⟶ Spec (.of K)) [IsProper s]

def mk : ZeroCycle X →+ CH0 s := QuotientAddGroup.mk' (relations s)

theorem mk_surjective : Function.Surjective (mk s) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_fiber_eq {A : Type u} [CommRing A] [IsDomain A] [Algebra K[X] A]
    [Module.Finite K[X] A] [Module.Free K[X] A]
    (g : Spec (.of A) ⟶ X) (hg : g ≫ s = Family.base K A) :
    mk s (Family.fiber s g hg 0) = mk s (Family.fiber s g hg 1) :=
  QuotientAddGroup.eq_iff_sub_mem.mpr
    (AddSubgroup.subset_closure (FiberDifference.mk (p := s) A g hg))

def degree : CH0 s →+ ℤ :=
  QuotientAddGroup.lift _ (ZeroCycle.degree s) (relations_le_ker_degree s)

@[simp] theorem degree_mk (z : ZeroCycle X) :
    degree s (mk s z) = ZeroCycle.degree s z := rfl

variable (q : Y ⟶ Spec (.of K)) [IsProper q] (f : X ⟶ Y) [LocallyOfFiniteType f]
  (hf : f ≫ q = s)

/-- Pushforward on classes over a common ground field. -/
def push : CH0 s →+ CH0 q :=
  letI := LocallyOfFiniteType.jacobsonSpace q
  QuotientAddGroup.map _ _ (ZeroCycle.push f) (push_relations s q f hf)

@[simp] theorem push_mk [JacobsonSpace Y] (z : ZeroCycle X) :
    push s q f hf (mk s z) = mk q (ZeroCycle.push f z) := rfl

@[simp] theorem degree_push (z : CH0 s) :
    degree q (push s q f hf z) = degree s z := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨z, rfl⟩ := mk_surjective s z
  rw [push_mk, degree_mk, degree_mk, ZeroCycle.degree_push, hf]

theorem push_comp {Z : Scheme.{u}} (r : Z ⟶ Spec (.of K)) [IsProper r]
    (g : Y ⟶ Z) [LocallyOfFiniteType g] (hg : g ≫ r = q) (z : CH0 s) :
    push s r (f ≫ g) (by rw [Category.assoc, hg, hf]) z =
      push q r g hg (push s q f hf z) := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  letI := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨z, rfl⟩ := mk_surjective s z
  rw [push_mk, push_mk, push_mk, ZeroCycle.push_comp]

end CH0
end ConjectureE
