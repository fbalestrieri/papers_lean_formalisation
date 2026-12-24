import ConjectureEGeometry.SeveriBrauerProduct
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Projective varieties and geometric simple connectedness

Projectivity is a closed immersion over the field into the Proj of
a standard graded polynomial ring. The geometric fundamental group is
trivial precisely when connected finite étale covers of the geometric
variety are isomorphisms.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k] (n : ℕ)

namespace ProjectiveSpace

def constantMap : k →+* (projGrading k n 0) where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)

theorem constant_bijective : Function.Bijective (constantMap k n) := by
  constructor
  · intro x y he
    exact MvPolynomial.C_injective _ _ (congrArg Subtype.val he)
  · rintro ⟨f,hf⟩
    rw [projGrading, MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hf
    obtain ⟨a,rfl⟩ := hf
    exact ⟨a,rfl⟩

theorem proper : IsProper (projectiveStructure k n) := by
  let c := CommRingCat.ofHom (constantMap k n)
  haveI : IsIso c := (ConcreteCategory.isIso_iff_bijective c).mpr (constant_bijective k n)
  haveI : IsScalarTower k (projGrading k n 0) (MvPolynomial (Fin (n+1)) k) := by
    constructor
    intro a b c
    exact smul_mul_assoc a b.val c
  haveI : Algebra.FiniteType (projGrading k n 0) (MvPolynomial (Fin (n+1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  exact inferInstanceAs (IsProper (Proj.toSpecZero (projGrading k n) ≫ Spec.map c))

end ProjectiveSpace

variable {k} {X : Scheme.{0}} (p : X ⟶ Spec (.of k))

/-- Projectivity over the specified ground field. -/
def ProjectiveOver : Prop :=
  ∃ (d : ℕ) (j : X ⟶ Proj (projGrading k d)),
    IsClosedImmersion j ∧ j ≫ projectiveStructure k d = p

theorem ProjectiveOver.proper (h : ProjectiveOver p) : IsProper p := by
  obtain ⟨d,j,hj,rfl⟩ := h
  haveI := ProjectiveSpace.proper k d
  infer_instance

/-- Triviality of the geometric étale fundamental group, stated using
the finite étale covers of the geometric fibre. -/
def GeometricallySimplyConnected : Prop :=
  let T := pullback p (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  ∀ (Y : Scheme.{0}) (f : Y ⟶ T), ConnectedSpace Y → IsFinite f → Etale f → IsIso f

structure Variety : Prop where
  smooth : Smooth p
  projective : ProjectiveOver p
  geometricallyIntegral : GeometricallyIntegral p

theorem Variety.proper (h : Variety p) : IsProper p := h.projective.proper p

theorem Variety.integral (h : Variety p) : IsIntegral X := by
  haveI := h.geometricallyIntegral
  exact GeometricallyIntegral.isIntegral_of_subsingleton p

theorem Variety.nonempty (h : Variety p) : Nonempty X := by
  haveI := h.integral p
  infer_instance

end
end ConjectureE
