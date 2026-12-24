import ConjectureEGeometry.IncidenceDescent
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Flat.Basic

/-! # Recovery of a reduced cycle by the marked incidence correspondence

Over an affine chart the fibre at the unordered point of a reduced cycle is
its reduced support, with its original residue fields. The isomorphism
intertwines the marked-coordinate morphism with the closed immersion of the support.
-/
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

variable {k K A : Type u} [Field k] [Field K] [ck : CharZero k] [CharZero K] [Algebra k K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
variable (K) (z : Finset (MaximalSpectrum (BaseChange k K A)))
local notation "Ω" => AlgebraicClosure K
local notation "m" => cycleDegree (C := BaseChange k K A) K z
local notation "D" => invariantRing k A (Fin m)
attribute [local instance] markedAlgebra markedScalars Ideal.Quotient.field

local instance pointScalars : Algebra D K := (pointOfCycle K z).toRingHom.toAlgebra

variable (i : Fin (cycleDegree (C := BaseChange k K A) K z))
local notation "M" => markedRing k A (Fin m) i
local notation "F" => geometricFibre (k := k) (A := A) (L := K) i

abbrev supportAlgebra := (x : z) → Residue x.val

def supportRestriction : BaseChange k K A →ₐ[K] supportAlgebra K z :=
  Pi.algHom K (fun x : z => Residue x.val) (fun x => Ideal.Quotient.mkₐ K x.val.asIdeal)

omit [CharZero k] [CharZero K] [Algebra.FiniteType k A] in
theorem supportRestriction_surjective : Function.Surjective (supportRestriction K z) := by
  intro b
  obtain ⟨a, h⟩ := Ideal.pi_quotient_surjective (I := fun x : z => x.val.asIdeal)
    (fun x y h => MaximalSpectrum.isCoprime_of_ne (fun eq => h (Subtype.ext eq))) b
  exact ⟨a, funext h⟩

private def markedOverField : A →ₐ[k] F where
  toFun := markedValue (k := k) (L := K) i
  map_zero' := by simp [markedValue]
  map_one' := by simp [markedValue, Algebra.TensorProduct.one_def]
  map_add' _ _ := by simp [markedValue, TensorProduct.tmul_add]
  map_mul' _ _ := by simp [markedValue, Algebra.TensorProduct.tmul_mul_tmul]
  commutes' r := by
    change 1 ⊗ₜ[D] (markedCoordinate k A (Fin m) i (algebraMap k A r)) = _
    rw [AlgHom.commutes]
    have eq : algebraMap k M r = algebraMap D M (algebraMap k D r) := rfl
    rw [eq]
    change (Algebra.TensorProduct.includeRight : M →ₐ[D] F) (algebraMap D M (algebraMap k D r)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply D K F,
      show algebraMap D K (algebraMap k D r) = algebraMap k K r from (pointOfCycle K z).commutes r]
    rfl

/-- Coordinate homomorphism of the marked fibre's natural map to the original chart after scalar extension. -/
def incidenceRestriction : BaseChange k K A →ₐ[K] F := AlgHom.liftEquiv k K A F (markedOverField K z i)

include ck in
private def geometricEvaluation : F →ₐ[K] (Fin m → Ω) :=
  (((scalarFibreEquiv (k := k) (A := A) (K := K) (L := Ω) i).trans
    (markedFibreEquiv (tupleOfCycle K z) i (pointOfCycle_overClosure K z)
      (tupleOfCycle_injective K z))).toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight

private theorem geometricEvaluation_injective : Function.Injective (geometricEvaluation K z i) := by
  letI : Module.Free K F := Module.Free.of_divisionRing K F
  letI : Module.Flat K F := Module.Flat.of_free
  exact ((scalarFibreEquiv (k := k) (A := A) (K := K) (L := Ω) i).trans
    (markedFibreEquiv (tupleOfCycle K z) i (pointOfCycle_overClosure K z)
      (tupleOfCycle_injective K z))).injective.comp
        (Algebra.TensorProduct.includeRight_injective (algebraMap K Ω).injective)

private theorem geometricEvaluation_coordinate (a : A) (j : Fin m) :
    geometricEvaluation K z i (markedValue (k := k) (L := K) i a) j = tupleOfCycle K z j a := by
  change evaluateMark (tupleOfCycle K z) i (pointOfCycle_overClosure K z) j
    (Algebra.TensorProduct.cancelBaseChange D K Ω Ω M ((1 : Ω) ⊗ₜ[K] ((1 : K) ⊗ₜ[D] _))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  exact evaluateMark_value _ _ _ _ _

private theorem eval_incidence (a : BaseChange k K A) (j : Fin m) :
    geometricEvaluation K z i (incidenceRestriction K z i a) j =
      geometricTuple K z (numbering K z j) a := by
  have eq : ((Pi.evalAlgHom K (fun _ : Fin m => Ω) j).comp
      ((geometricEvaluation K z i).comp (incidenceRestriction K z i))) =
      geometricTuple K z (numbering K z j) := by
    apply Algebra.TensorProduct.ext'
    intro b c
    rw [show b ⊗ₜ[k] c = b • ((1 : K) ⊗ₜ[k] c) by simp [TensorProduct.smul_tmul'], map_smul, map_smul]
    congr 1
    change geometricEvaluation K z i ((AlgHom.liftEquiv k K A F (markedOverField K z i)) (1 ⊗ₜ[k] c)) j = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact geometricEvaluation_coordinate K z i c j
  exact DFunLike.congr_fun eq a

private theorem incidence_eq_zero_iff (a : BaseChange k K A) :
    incidenceRestriction K z i a = 0 ↔ supportRestriction K z a = 0 := by
  constructor
  · intro h
    funext x
    let j := (numbering K z).symm ⟨x, IsAlgClosed.lift⟩
    have e := eval_incidence K z i a j
    rw [h, map_zero] at e
    dsimp only [j] at e
    rw [Equiv.apply_symm_apply] at e
    exact (IsAlgClosed.lift : Residue x.val →ₐ[K] Ω).injective (e.symm.trans (map_zero _).symm)
  · intro h
    apply geometricEvaluation_injective K z i
    rw [map_zero]
    funext j
    rw [eval_incidence]
    obtain ⟨x, f⟩ := numbering K z j
    exact (congrArg f (congrFun h x)).trans f.map_zero

include ck in
theorem exists_supportEquiv :
    ∃ e : F ≃ₐ[K] supportAlgebra K z,
      ∀ a : BaseChange k K A, e (incidenceRestriction K z i a) = supportRestriction K z a := by
  let q := supportRestriction K z
  let h := incidenceRestriction K z i
  have hq := supportRestriction_surjective K z
  have hk : RingHom.ker q.toRingHom ≤ RingHom.ker h.toRingHom :=
    fun a ha => (incidence_eq_zero_iff K z i a).mpr ha
  let f := AlgHom.liftOfSurjective q hq h hk
  have eq (a : BaseChange k K A) : f (q a) = h a := AlgHom.liftOfSurjective_apply q hq h hk a
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨a, rfl⟩ := hq b
    exact (incidence_eq_zero_iff K z i a).mp ((eq a).symm.trans hb)
  have dimF : Module.finrank K F = m := (markedFibre_finrank (K := K) (tupleOfCycle K z)
    (pointOfCycle_overClosure K z) (tupleOfCycle_injective K z) i).trans (Fintype.card_fin m)
  have dimS : Module.finrank K (supportAlgebra K z) = m := by
    apply Module.finrank_pi_fintype
  letI : Module.Free K F := Module.Free.of_divisionRing K F
  haveI : Module.Finite K F := Module.finite_of_finrank_pos (dimF.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (dimS.trans dimF.symm)).mp hi
  let e := AlgEquiv.ofBijective f ⟨hi, surj⟩
  exact ⟨e.symm, fun a => e.injective (by rw [e.apply_symm_apply]; exact (eq a).symm)⟩

end
end ConjectureEGeometry.AffineSymmetricPower
