import ConjectureEGeometry.AffineSymmetricPower
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Monoidal.Mon

/-! # A reduced effective cycle gives an unordered point

The geometric points belonging to a closed point are indexed by all embeddings of
its residue field in an algebraic closure. Their number is the residue degree in
characteristic zero. This constructs a rational point on the fixed affine symmetric
power from the reduced cycle over an extension of the ground field.
-/
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

variable {k K C : Type u} [Field k] [Field K] [CharZero K] [Algebra k K] [CommRing C] [Algebra K C]
variable [Algebra.FiniteType K C]

attribute [local instance] Ideal.Quotient.field

/-- The residue field of a closed point in the affine chart. -/
abbrev Residue (x : MaximalSpectrum C) := C ⧸ x.asIdeal

instance finite_residue (x : MaximalSpectrum C) : Module.Finite K (Residue x) :=
  finite_of_finite_type_of_isJacobsonRing K (Residue x)

variable (K) (s : Finset (MaximalSpectrum C))

abbrev GeometricIndex := (x : s) × (Residue x.val →ₐ[K] AlgebraicClosure K)

def cycleDegree : ℕ := ∑ x : s, Module.finrank K (Residue x.val)

theorem card_geometricIndex : Fintype.card (GeometricIndex K s) = cycleDegree K s := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun x _ => AlgHom.card_of_splits K (Residue x.val) (AlgebraicClosure K)
    (fun _ => IsAlgClosed.splits _)

def geometricTuple (i : GeometricIndex K s) : C →ₐ[K] AlgebraicClosure K :=
  i.2.comp (Ideal.Quotient.mkₐ K i.1.val.asIdeal)

private def permuteEmbeddings (γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    Equiv.Perm (GeometricIndex K s) :=
  Equiv.sigmaCongrRight (fun _ => {
    toFun := fun f => γ.toAlgHom.comp f
    invFun := fun f => γ.symm.toAlgHom.comp f
    left_inv := fun _ => AlgHom.ext fun _ => γ.symm_apply_apply _
    right_inv := fun _ => AlgHom.ext fun _ => γ.apply_symm_apply _ })

omit [CharZero K] [Algebra.FiniteType K C] in
theorem geometricTuple_injective : Function.Injective (geometricTuple K s) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have eqKer : x.val.asIdeal = y.val.asIdeal := by
    ext a
    have e := DFunLike.congr_fun h a
    change i (Ideal.Quotient.mk _ a) = j (Ideal.Quotient.mk _ a) at e
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun hz => j.injective ((e.symm.trans (by simp [hz])).trans j.map_zero.symm),
      fun hz => i.injective ((e.trans (by simp [hz])).trans i.map_zero.symm)⟩
  have eqXY : x = y := Subtype.ext (MaximalSpectrum.ext eqKer)
  subst y
  have eqIJ : i = j := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact DFunLike.congr_fun h a
  subst j
  rfl

variable {A : Type u} [CommRing A] [Algebra k A]
abbrev BaseChange (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A] := K ⊗[k] A

/-- A tuple of geometric points of the scalar extension, viewed on the original affine scheme. -/
def restrictPoint (f : BaseChange k K A →ₐ[K] AlgebraicClosure K) : A →ₐ[k] AlgebraicClosure K :=
  (f.restrictScalars k).comp Algebra.TensorProduct.includeRight

omit [CharZero K] in
theorem restrictPoint_injective : Function.Injective (restrictPoint (k := k) (K := K) (A := A)) := by
  intro f g h
  apply Algebra.TensorProduct.ext'
  intro b a
  have ea := DFunLike.congr_fun h a
  change f (1 ⊗ₜ[k] a) = g (1 ⊗ₜ[k] a) at ea
  rw [show b ⊗ₜ[k] a = b • (1 ⊗ₜ[k] a) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul, ea]

variable [Algebra.FiniteType k A]
variable (z : Finset (MaximalSpectrum (BaseChange k K A)))

abbrev numbering : Fin (cycleDegree (C := BaseChange k K A) K z) ≃ GeometricIndex (C := BaseChange k K A) K z :=
  (Fintype.equivFinOfCardEq (card_geometricIndex (C := BaseChange k K A) K z)).symm

def tupleOfCycle (i : Fin (cycleDegree (C := BaseChange k K A) K z)) : A →ₐ[k] AlgebraicClosure K :=
  restrictPoint K (geometricTuple (C := BaseChange k K A) K z (numbering K z i))

theorem tupleOfCycle_injective : Function.Injective (tupleOfCycle K z) :=
  (restrictPoint_injective (k := k) (K := K) (A := A)).comp ((geometricTuple_injective (C := BaseChange k K A) K z).comp (numbering K z).injective)

theorem tupleOfCycle_stable : GaloisStable K (tupleOfCycle K z) := by
  apply stable_reindex K (numbering K z) (fun i => restrictPoint K (geometricTuple (C := BaseChange k K A) K z i))
  intro γ
  exact ⟨permuteEmbeddings (C := BaseChange k K A) K z γ, fun _ => rfl⟩

/-- The K-point on the degree-m affine symmetric power over the original ground field. -/
def pointOfCycle : invariantRing k A (Fin (cycleDegree (C := BaseChange k K A) K z)) →ₐ[k] K :=
  descendedEval K (tupleOfCycle K z) (tupleOfCycle_stable K z)

theorem pointOfCycle_overClosure (a : invariantRing k A (Fin (cycleDegree (C := BaseChange k K A) K z))) :
    algebraMap K (AlgebraicClosure K) (pointOfCycle K z a) = evaluate (tupleOfCycle K z) a.val :=
  algebraMap_descendedEval K _ _ a

/-- The same point as a morphism of actual affine schemes. -/
def schemePointOfCycle : Spec (.of K) ⟶ Spec (.of (invariantRing k A (Fin (cycleDegree (C := BaseChange k K A) K z)))) :=
  Spec.map (CommRingCat.ofHom (pointOfCycle K z).toRingHom)

end
end ConjectureEGeometry.AffineSymmetricPower
