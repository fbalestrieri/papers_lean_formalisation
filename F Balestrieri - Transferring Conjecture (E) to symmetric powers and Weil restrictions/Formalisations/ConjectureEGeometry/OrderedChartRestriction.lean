import ConjectureEGeometry.MarkedIncidence

/-! # Restricting an ordered configuration to a principal chart

All coordinates of an ordered configuration belong to D(a) precisely on
the basic open defined by the product of the coordinate copies of a. Here
the comparison is an isomorphism of algebras and commutes with the maps
on each coordinate.
-/
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] (ι : Type) [Fintype ι] [DecidableEq ι]
local notation "B" => ProductAlgebra k A ι

def chartDenominator (a : A) : invariantRing k A ι :=
  ⟨∏ i : ι, coord k A ι i a, fun σ => by
    simp only [map_prod, permute_coord]
    exact Equiv.prod_comp σ (fun i => coord k A ι i a)⟩

variable (a : A)
local notation "C" => ProductAlgebra k (Localization.Away a) ι

def orderedRestriction : B →ₐ[k] ProductAlgebra k (Localization.Away a) ι :=
  evaluate fun i => (coord k _ ι i).comp (Algebra.algHom k A (Localization.Away a))

@[simp] theorem orderedRestriction_coord (i : ι) (x : A) :
    orderedRestriction k ι a (coord k A ι i x) = coord k _ ι i (algebraMap A (Localization.Away a) x) :=
  evaluate_single _ _ _

private theorem unitProduct : IsUnit (orderedRestriction k ι a (chartDenominator k ι a).val) := by
  simp only [chartDenominator, map_prod, orderedRestriction_coord]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i => (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map (coord k _ ι i)

private abbrev orderedAway := Localization.Away (chartDenominator k ι a).val
local notation "L" => orderedAway k ι a

private def forwardMap : L →ₐ[k] C where
  __ := IsLocalization.Away.lift _ (g := (orderedRestriction k ι a).toRingHom) (unitProduct k ι a)
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k B L]
    exact (IsLocalization.Away.lift_eq (S := L) (g := (orderedRestriction k ι a).toRingHom) _ (unitProduct k ι a) _).trans ((orderedRestriction k ι a).commutes r)

private theorem forward_base (x : B) : forwardMap k ι a (algebraMap B L x) = orderedRestriction k ι a x :=
  IsLocalization.Away.lift_eq (S := L) (g := (orderedRestriction k ι a).toRingHom) _ (unitProduct k ι a) x

private theorem unitCoord (i : ι) : IsUnit (((algebraMap B L).comp (coord k A ι i).toRingHom) a) :=
  IsLocalization.Away.isUnit_of_dvd (chartDenominator k ι a).val
    (Finset.dvd_prod_of_mem (fun j => coord k A ι j a) (Finset.mem_univ i))

private def backwardCoord (i : ι) : Localization.Away a →ₐ[k] L := by
  let g := (algebraMap B L).comp (coord k A ι i).toRingHom
  have unit : IsUnit (g a) := unitCoord k ι a i
  refine { (IsLocalization.Away.lift a (S := Localization.Away a) unit) with commutes' := fun r => ?_ }
  rw [IsScalarTower.algebraMap_apply k A (Localization.Away a)]
  refine (IsLocalization.Away.lift_eq (S := Localization.Away a) (g := g) a unit _).trans ?_
  change algebraMap B L (coord k A ι i (algebraMap k A r)) = _
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply k B L]

private theorem backward_coord (i : ι) (x : A) :
    backwardCoord k ι a i (algebraMap A (Localization.Away a) x) = algebraMap B L (coord k A ι i x) :=
  IsLocalization.Away.lift_eq (S := Localization.Away a) (g := (algebraMap B L).comp (coord k A ι i).toRingHom) a (unitCoord k ι a i) x

private def backwardMap : C →ₐ[k] L := evaluate (backwardCoord k ι a)

private theorem backward_forward_base : (backwardMap k ι a).comp (orderedRestriction k ι a) = Algebra.algHom k B L := by
  apply PiTensorProduct.algHom_ext
  intro i
  exact AlgHom.ext (fun x => (congrArg (backwardMap k ι a) (orderedRestriction_coord k ι a i x)).trans
    ((evaluate_single _ _ _).trans (backward_coord k ι a i x)))

def orderedChartEquiv : L ≃ₐ[k] C :=
  AlgEquiv.ofAlgHom (forwardMap k ι a) (backwardMap k ι a) (by
    apply PiTensorProduct.algHom_ext
    intro i
    apply IsLocalization.algHom_ext (Submonoid.powers a)
    apply AlgHom.ext
    intro x
    change forwardMap k ι a (backwardMap k ι a (coord k _ ι i (algebraMap A (Localization.Away a) x))) = _
    rw [show backwardMap k ι a (coord k _ ι i (algebraMap A (Localization.Away a) x)) = _ from
      (evaluate_single _ _ _).trans (backward_coord k ι a i x)]
    exact (forward_base k ι a _).trans (orderedRestriction_coord k ι a i x)) (by
    apply IsLocalization.algHom_ext (Submonoid.powers (chartDenominator k ι a).val)
    apply AlgHom.ext
    intro x
    change backwardMap k ι a (forwardMap k ι a (algebraMap B L x)) = _
    exact (congrArg (backwardMap k ι a) (forward_base k ι a x)).trans (DFunLike.congr_fun (backward_forward_base k ι a) x))

theorem orderedChartEquiv_base (x : B) : orderedChartEquiv k ι a (algebraMap B L x) = orderedRestriction k ι a x :=
  forward_base k ι a x

end
end ConjectureEGeometry.AffineSymmetricPower
