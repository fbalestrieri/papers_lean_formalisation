import Mathlib.RingTheory.PiTensorProduct
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent of a Galois-stable tuple to the affine symmetric power

The symmetric group permutes the factors of the tensor power. Evaluating
invariant coordinates on a Galois-stable tuple gives values in the ground
field, independently of the ordering.
-/
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u v w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The affine product of the indexed copies has this coordinate algebra. -/
abbrev ProductAlgebra (k A : Type u) (ι : Type v) [Field k] [CommRing A] [Algebra k A] := ⨂[k] (_ : ι), A

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Evaluate on an ordered tuple of geometric or arithmetic points. -/
def evaluate (t : ι → A →ₐ[k] B) : ProductAlgebra k A ι →ₐ[k] B :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra k ι B).compLinearMap fun i => (t i).toLinearMap)
    (by simp [MultilinearMap.mkPiAlgebra_apply])
    (by intro x y; simp [MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib])

@[simp] theorem evaluate_single (t : ι → A →ₐ[k] B) (i : ι) (a : A) :
    evaluate t (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => A) i a) = t i a := by
  simp [evaluate, PiTensorProduct.singleAlgHom_apply, MultilinearMap.mkPiAlgebra_apply,
    Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']

/-- Permute the coordinate factors of the actual tensor power. -/
def permute (σ : Equiv.Perm ι) : ProductAlgebra k A ι →ₐ[k] ProductAlgebra k A ι :=
  evaluate fun i => PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => A) (σ i)

/-- The affine invariant ring. -/
def invariantRing (k A : Type u) (ι : Type v) [Field k] [CommRing A] [Algebra k A] [Fintype ι] [DecidableEq ι] :
    Subalgebra k (ProductAlgebra k A ι) where
  carrier := {a | ∀ σ : Equiv.Perm ι, permute σ a = a}
  mul_mem' ha hb σ := by rw [map_mul, ha σ, hb σ]
  add_mem' ha hb σ := by rw [map_add, ha σ, hb σ]
  algebraMap_mem' r σ := (permute σ).commutes r

variable (K : Type u) [Field K] [Algebra k K] {F : Type u} [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]

/-- Galois stability for points over K of an affine symmetric power defined over k. -/

def GaloisStable (t : ι → A →ₐ[k] F) : Prop :=
  ∀ γ : F ≃ₐ[K] F, ∃ σ : Equiv.Perm ι, ∀ i, (γ.toAlgHom.restrictScalars k).comp (t i) = t (σ i)

variable [IsGalois K F]

theorem eval_fixed (t : ι → A →ₐ[k] F) (ht : GaloisStable K t) (a : invariantRing k A ι) :
    evaluate t a.val ∈ Set.range (algebraMap K F) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro γ
  obtain ⟨σ, hσ⟩ := ht γ
  have en : (γ.toAlgHom.restrictScalars k).comp (evaluate t) = (evaluate t).comp (permute σ) := by
    apply PiTensorProduct.algHom_ext
    intro i
    ext x
    simpa only [AlgHom.comp_apply, permute, evaluate_single] using DFunLike.congr_fun (hσ i) x
  have e := DFunLike.congr_fun en a.val
  simpa only [AlgHom.comp_apply, a.property σ] using e

/-- The unordered tuple is a point over the ground field. -/
def descendedEval (t : ι → A →ₐ[k] F) (ht : GaloisStable K t) : invariantRing k A ι →ₐ[k] K where
  toFun a := (eval_fixed K t ht a).choose
  map_zero' := (algebraMap K F).injective (by rw [(eval_fixed K t ht 0).choose_spec]; simp)
  map_one' := (algebraMap K F).injective (by rw [(eval_fixed K t ht 1).choose_spec]; simp)
  map_mul' a b := (algebraMap K F).injective (by rw [map_mul, (eval_fixed K t ht (a*b)).choose_spec, (eval_fixed K t ht a).choose_spec, (eval_fixed K t ht b).choose_spec]; simp)
  map_add' a b := (algebraMap K F).injective (by rw [map_add, (eval_fixed K t ht (a+b)).choose_spec, (eval_fixed K t ht a).choose_spec, (eval_fixed K t ht b).choose_spec]; simp)
  commutes' r := (algebraMap K F).injective (by rw [(eval_fixed K t ht _).choose_spec]; simp [IsScalarTower.algebraMap_apply k K F])

@[simp] theorem algebraMap_descendedEval (t : ι → A →ₐ[k] F) (ht : GaloisStable K t) (a : invariantRing k A ι) :
    algebraMap K F (descendedEval K t ht a) = evaluate t a.val := (eval_fixed K t ht a).choose_spec

omit [Fintype ι] [DecidableEq ι] [IsGalois K F] in
/-- Renumbering a Galois-stable tuple gives a Galois-stable tuple. -/
theorem stable_reindex {j : Type w} (e : j ≃ ι) (t : ι → A →ₐ[k] F)
    (ht : GaloisStable K t) : GaloisStable K (fun i => t (e i)) := by
  intro γ
  obtain ⟨σ, hσ⟩ := ht γ
  exact ⟨(e.trans σ).trans e.symm, fun i => by simpa using hσ (e i)⟩

end
end ConjectureEGeometry.AffineSymmetricPower
