import ConjectureEGeometry.MarkedPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.CosetCover

/-! # The marked incidence fibre on distinct geometric tuples

On a tuple (xⱼ) separated by a function a, specialization of the discriminant
is a unit. The elementary interpolation identity therefore makes the marked
fibre monogenic. Its split characteristic polynomial and the resulting m
distinct evaluations identify its coordinate algebra with a product of m fields.
-/
open Polynomial
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u
variable {k A L : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Field L] [Algebra k L] (t : ι → A →ₐ[k] L)
local notation "B" => ProductAlgebra k A ι
local notation "D" => invariantRing k A ι

local instance markedAlgebra (i : ι) : Algebra D (markedRing k A ι i) := (forgetMark k A ι i).toRingHom.toAlgebra
local instance markedScalars (i : ι) : IsScalarTower D (markedRing k A ι i) B := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (i : ι) [Algebra (invariantRing k A ι) L]
    (agree : ∀ q : invariantRing k A ι, algebraMap (invariantRing k A ι) L q = evaluate t q.val)

abbrev geometricFibre := L ⊗[D] (markedRing k A ι i)

abbrev markedValue (a : A) : geometricFibre (k := k) (A := A) (L := L) i :=
  1 ⊗ₜ[D] markedCoordinate k A ι i a

private def fieldPoint (j : ι) : (markedRing k A ι i) →ₐ[D] L where
  toFun y := evaluate t (permute (Equiv.swap i j) y.val)
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  commutes' d := by
    change evaluate t (permute (Equiv.swap i j) d.val) = algebraMap D L d
    rw [d.property, agree]

def evaluateMark (j : ι) : geometricFibre (k := k) (A := A) (L := L) i →ₐ[L] L :=
  AlgHom.liftEquiv D L (markedRing k A ι i) L (fieldPoint t i agree j)

theorem evaluateMark_value (j : ι) (a : A) :
    evaluateMark t i agree j (markedValue (k := k) i a) = t j a := by
  rw [markedValue, evaluateMark, AlgHom.liftEquiv_tmul, one_smul]
  change evaluate t (permute (Equiv.swap i j) (coord k A ι i a)) = t j a
  rw [permute_coord, Equiv.swap_apply_left, coord, evaluate_single]

def fibreEvaluations : geometricFibre (k := k) (A := A) (L := L) i →ₐ[L] (ι → L) :=
  Pi.algHom L (fun _ : ι => L) (evaluateMark t i agree)

omit [Algebra (invariantRing k A ι) L] [DecidableEq ι] in
/-- A finite family of distinct geometric points on an affine scheme over an
infinite field is separated by a single affine coordinate from the ground field. -/
theorem exists_separating_element [Infinite k] (ht : Function.Injective t) :
    ∃ a : A, Function.Injective (fun j => t j a) := by
  classical
  by_contra! h
  let J := {s : ι × ι // s.1 ≠ s.2}
  let U (s : J) : Subspace k A := LinearMap.ker ((t s.val.1).toLinearMap - (t s.val.2).toLinearMap)
  have covers : ⋃ s : J, (U s : Set A) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨j,l,e,n⟩ := Function.not_injective_iff.mp (h a)
    exact Set.mem_iUnion.mpr ⟨⟨(j,l),n⟩, sub_eq_zero.mpr e⟩
  obtain ⟨s, hs⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ covers
  apply s.property
  apply ht
  apply AlgHom.ext
  intro a
  apply sub_eq_zero.mp
  exact (show a ∈ U s from hs.symm ▸ Submodule.mem_top)

include agree in
theorem nonzero_discriminant (a : A) (sep : Function.Injective (fun j => t j a)) :
    algebraMap D L (discriminant (k := k) (ι := ι) a) ≠ 0 := by
  rw [agree]
  simp only [discriminant, derivativeFactor, map_prod, map_sub, evaluate_single]
  refine Finset.prod_ne_zero_iff.mpr (fun j _ => Finset.prod_ne_zero_iff.mpr (fun l hl => ?_))
  exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hl) (sep h).symm)

include agree in
private theorem specialized_characteristic (a : A) :
    (characteristic (k := k) (ι := ι) a).map (algebraMap D L) = ∏ j, (X - C (t j a)) := by
  have maps : algebraMap D L = (evaluate t).toRingHom.comp (algebraMap D B) := RingHom.ext agree
  rw [maps, ← Polynomial.map_map, characteristic_map]
  change (∏ j : ι, (X - C (coord k A ι j a))).map (evaluate t).toRingHom = _
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coord, evaluate_single]

private theorem marked_relation (a : A) : aeval (markedCoordinate k A ι i a) (characteristic (k := k) (ι := ι) a) = 0 := by
  let φ := IsScalarTower.toAlgHom D (markedRing k A ι i) B
  apply (show Function.Injective φ from Subtype.val_injective)
  rw [← Polynomial.aeval_algHom_apply, map_zero, aeval_def, ← eval_map, characteristic_map]
  change (∏ j : ι, (X - C (coord k A ι j a))).eval (coord k A ι i a) = 0
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private abbrev fibreInclusion : (markedRing k A ι i) →ₐ[D] geometricFibre (k := k) (A := A) (L := L) i := Algebra.TensorProduct.includeRight

omit [Algebra k L] in
private theorem map_polynomial (P : Polynomial D) (a : A) :
    fibreInclusion (k := k) (A := A) i (aeval (markedCoordinate k A ι i a) P) =
      aeval (markedValue (k := k) (L := L) i a) (P.map (algebraMap D L)) := by
  rw [← Polynomial.aeval_algHom_apply, aeval_def, aeval_def, Polynomial.eval₂_map,
    ← IsScalarTower.algebraMap_eq D L (geometricFibre (k := k) (A := A) (L := L) i)]
  rfl

include agree in
private theorem monogenic (a : A) (sep : Function.Injective (fun j => t j a)) :
    Function.Surjective (aeval (markedValue (k := k) (L := L) i a) : Polynomial L →ₐ[L] geometricFibre (k := k) (A := A) (L := L) i) := by
  let g : Polynomial L →ₐ[L] geometricFibre (k := k) (A := A) (L := L) i := aeval (markedValue (k := k) (L := L) i a)
  have elem (y : (markedRing k A ι i)) : fibreInclusion (k := k) (A := A) (L := L) i y ∈ g.range := by
    obtain ⟨P, hp⟩ := exists_interpolating_polynomial i a y
    let d := discriminant (k := k) (ι := ι) a
    have eq : aeval (markedCoordinate k A ι i a) P = algebraMap D (markedRing k A ι i) d * y := by
      let φ := IsScalarTower.toAlgHom D (markedRing k A ι i) B
      apply (show Function.Injective φ from Subtype.val_injective)
      rw [← Polynomial.aeval_algHom_apply, aeval_def, ← eval_map]
      exact hp
    have hi := congrArg (fibreInclusion (k := k) (A := A) (L := L) i) eq
    rw [map_polynomial, map_mul, AlgHom.commutes] at hi
    let r := algebraMap D L d
    have hr : r ≠ 0 := nonzero_discriminant t agree a sep
    have hi' : g (P.map (algebraMap D L)) = algebraMap L _ r * fibreInclusion (k := k) (A := A) i y := by
      rw [← IsScalarTower.algebraMap_apply D L]; exact hi
    refine ⟨C r⁻¹ * P.map (algebraMap D L), ?_⟩
    change g (C r⁻¹ * P.map (algebraMap D L)) = _
    rw [map_mul, show g (C r⁻¹) = algebraMap L _ r⁻¹ from aeval_C _ _, hi', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
  intro y
  change y ∈ g.range
  induction y using TensorProduct.induction_on with
  | zero => exact g.range.zero_mem
  | tmul z y =>
    change z ⊗ₜ[D] y ∈ g.range
    have he := g.range.smul_mem (elem y) z
    simpa [fibreInclusion, TensorProduct.smul_tmul'] using he
  | add y w hy hw => exact g.range.add_mem hy hw

/-- On a geometrically distinct tuple, its marked fibre is the split algebra
with one factor for each coordinate of the tuple. -/
theorem fibreEvaluations_bijective [Infinite k] (ht : Function.Injective t) :
    Function.Bijective (fibreEvaluations t i agree) := by
  obtain ⟨a,hs⟩ := exists_separating_element t ht
  let x := markedValue (k := k) (L := L) i a
  let v (j : ι) := t j a
  have ev (P : Polynomial L) (j : ι) : fibreEvaluations t i agree (aeval x P) j = P.eval (v j) := by
    change evaluateMark t i agree j (aeval x P) = _
    rw [← Polynomial.aeval_algHom_apply, evaluateMark_value]; simp [v]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨P, rfl⟩ := monogenic t i agree a hs z
    let Q := (characteristic (k := k) (ι := ι) a).map (algebraMap D L)
    have root : aeval x Q = 0 := by
      rw [show aeval x Q = fibreInclusion (k := k) (A := A) i (aeval (markedCoordinate k A ι i a) (characteristic a)) from (map_polynomial i _ a).symm,
        marked_relation, map_zero]
    have Qdef : Q = ∏ j, (X - C (v j)) := specialized_characteristic t agree a
    have Qmon : Q.Monic := (characteristic_monic (k := k) (ι := ι) a).map _
    have Qdeg : Q.degree = Fintype.card ι := by rw [Qdef]; exact Lagrange.degree_nodal (s := Finset.univ) (v := v)
    let r := P %ₘ Q
    have hr : r.degree < (Finset.univ : Finset ι).card := (Polynomial.degree_modByMonic_lt P Qmon).trans_le (by simpa using Qdeg.le)
    have re : aeval x r = aeval x P := by simp [r, Polynomial.modByMonic_eq_sub_mul_div, root]
    have van (j : ι) : r.eval (v j) = 0 := (ev r j).symm.trans <| by rw [re]; exact congrFun hz j
    have rz : r = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hs.injOn hr (fun j _ => van j)
    rw [← re, rz, map_zero]
  · intro y
    refine ⟨aeval x (Lagrange.interpolate Finset.univ v y), funext (fun j => ?_)⟩
    rw [ev]; exact Lagrange.eval_interpolate_at_node y hs.injOn (Finset.mem_univ _)

def markedFibreEquiv [Infinite k] (ht : Function.Injective t) :
    geometricFibre (k := k) (A := A) (L := L) i ≃ₐ[L] (ι → L) :=
  AlgEquiv.ofBijective (fibreEvaluations t i agree) (fibreEvaluations_bijective t i agree ht)

end
end ConjectureEGeometry.AffineSymmetricPower
