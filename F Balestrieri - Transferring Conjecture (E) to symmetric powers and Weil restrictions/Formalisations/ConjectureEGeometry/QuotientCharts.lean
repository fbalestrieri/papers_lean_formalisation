import ConjectureEGeometry.InvariantChartRestriction

/-! # Functorial affine charts of the permutation quotients

The quotient rings for the full group and a point stabilizer are functorial.
A localization of the chart of the original variety induces localization
of the quotient at the product of the coordinate copies of the denominator.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u
variable {k A B C : Type u} [Field k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tensorMap (f : A →ₐ[k] B) :
    ProductAlgebra k A ι →ₐ[k] ProductAlgebra k B ι :=
  evaluate fun j => (coord k B ι j).comp f

@[simp] theorem tensorMap_coord (f : A →ₐ[k] B) (j : ι) (a : A) :
    tensorMap f (coord k A ι j a) = coord k B ι j (f a) := evaluate_single _ _ _

theorem tensorMap_id : tensorMap (ι := ι) (AlgHom.id k A) = AlgHom.id k _ := by
  apply PiTensorProduct.algHom_ext
  exact fun j => AlgHom.ext (fun a => tensorMap_coord _ j a)

theorem tensorMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    tensorMap (ι := ι) (g.comp f) = (tensorMap g).comp (tensorMap f) := by
  apply PiTensorProduct.algHom_ext
  intro j
  apply AlgHom.ext
  intro a
  change tensorMap _ (coord k A ι j a) = tensorMap _ (tensorMap _ (coord k A ι j a))
  rw [tensorMap_coord, tensorMap_coord, tensorMap_coord]
  rfl

theorem tensorMap_perm (f : A →ₐ[k] B) (s : Equiv.Perm ι) :
    (permute s).comp (tensorMap f) = (tensorMap f).comp (permute s) := by
  apply PiTensorProduct.algHom_ext
  intro j
  apply AlgHom.ext
  intro a
  change permute s (tensorMap f (coord k A ι j a)) = tensorMap f (permute s (coord k A ι j a))
  rw [tensorMap_coord, permute_coord, permute_coord, tensorMap_coord]

variable (k A) (H : Set (Equiv.Perm ι))
/-- Permutations allowed in a chart. The full group and a marked stabilizer give
the two global schemes in the incidence. -/
def fixedChart : Subalgebra k (ProductAlgebra k A ι) where
  carrier := {b | ∀ s ∈ H, permute s b = b}
  algebraMap_mem' r s _ := (permute s).commutes r
  mul_mem' hb hc s hs := by rw [map_mul, hb _ hs, hc _ hs]
  add_mem' hb hc s hs := by rw [map_add, hb _ hs, hc _ hs]

variable {k A}
def fixedMap (f : A →ₐ[k] B) : fixedChart k A H →ₐ[k] fixedChart k B H :=
  ((tensorMap f).comp (fixedChart k A H).val).codRestrict _ (fun b s hs =>
    (DFunLike.congr_fun (tensorMap_perm f s) b.val).trans (congrArg _ (b.property s hs)))

theorem fixedMap_id : fixedMap H (AlgHom.id k A) = AlgHom.id k _ := by
  ext x : 1
  exact Subtype.ext (DFunLike.congr_fun tensorMap_id x.val)

theorem fixedMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    fixedMap H (g.comp f) = (fixedMap H g).comp (fixedMap H f) := by
  ext x : 1
  exact Subtype.ext (DFunLike.congr_fun (tensorMap_comp f g) x.val)

def fixedDenom (a : A) : fixedChart k A H :=
  ⟨(chartDenominator k ι a).val, fun s _ => (chartDenominator k ι a).property s⟩

private def tensorEquiv (e : A ≃ₐ[k] B) : ProductAlgebra k A ι ≃ₐ[k] ProductAlgebra k B ι :=
  AlgEquiv.ofAlgHom (tensorMap e.toAlgHom) (tensorMap e.symm.toAlgHom)
    (by rw [← tensorMap_comp, show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k B from AlgHom.ext e.apply_symm_apply, tensorMap_id])
    (by rw [← tensorMap_comp, show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k A from AlgHom.ext e.symm_apply_apply, tensorMap_id])

/-- This works with the actual section homomorphism of an affine open. -/
theorem fixedMap_localization (f : A →ₐ[k] B) (a : A)
    (hf : letI := f.toRingHom.toAlgebra; IsLocalization.Away a B) :
    letI := (fixedMap H f).toRingHom.toAlgebra; IsLocalization.Away (fixedDenom (k := k) H a) (fixedChart k B H) := by
  classical
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  letI : IsLocalization.Away a B := hf
  let e := (IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) B).restrictScalars k
  let F := tensorMap (ι := ι) f
  letI := F.toRingHom.toAlgebra
  let R := ProductAlgebra k A ι
  let L := Localization.Away (chartDenominator k ι a).val
  let E := (orderedChartEquiv k ι a).trans (tensorEquiv e)
  have comp : e.toAlgHom.comp (Algebra.algHom k A (Localization.Away a)) = f :=
    AlgHom.ext fun x => (IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) B).commutes x
  have Hbase (x : R) : E (algebraMap R L x) = F x := by
    change tensorMap e.toAlgHom (orderedChartEquiv k ι a (algebraMap R L x)) = _
    rw [orderedChartEquiv_base]
    exact (DFunLike.congr_fun (tensorMap_comp (ι := ι) _ e.toAlgHom).symm x).trans
      (DFunLike.congr_fun (congrArg (tensorMap (ι := ι)) comp) x)
  let E' : L ≃ₐ[R] ProductAlgebra k B ι := { E.toRingEquiv with commutes' := Hbase }
  have loc : IsLocalization.Away (fixedDenom (k := k) H a).val (ProductAlgebra k B ι) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (chartDenominator k ι a).val) E'
  exact fixedAway (G := H) F (fixedChart k A H) (fixedChart k B H)
    (fun s => permute s.val) (fun s => permute s.val)
    (fun x => ⟨fun h s => h s.val s.property, fun h s hs => h ⟨s,hs⟩⟩)
    (fun x => ⟨fun h s => h s.val s.property, fun h s hs => h ⟨s,hs⟩⟩)
    (fun s x => DFunLike.congr_fun (tensorMap_perm f s.val) x)
    (fixedMap H f) (fun _ => rfl) _ loc

/-- Every permutation-quotient point lifts to the ordered tensor power. -/
theorem exists_ordered_prime (x : PrimeSpectrum (fixedChart k A H)) :
    ∃ b : PrimeSpectrum (ProductAlgebra k A ι),
      PrimeSpectrum.comap (fixedChart k A H).val.toRingHom b = x := by
  let f := Subalgebra.inclusion (show invariantRing k A ι ≤ fixedChart k A H from fun b hb s _ => hb s)
  have int : ((fixedChart k A H).val.toRingHom.comp f.toRingHom).IsIntegral :=
    (Algebra.IsInvariant.isIntegral (invariantRing k A ι) (ProductAlgebra k A ι) (Equiv.Perm ι)).isIntegral
  exact int.tower_top.comap_surjective Subtype.val_injective x

theorem mem_denom_iff (b : PrimeSpectrum (ProductAlgebra k A ι)) (a : A) :
    PrimeSpectrum.comap (fixedChart k A H).val.toRingHom b ∈ PrimeSpectrum.basicOpen (fixedDenom (k := k) H a) ↔
      ∀ j, PrimeSpectrum.comap (coord k A ι j).toRingHom b ∈ PrimeSpectrum.basicOpen a := by
  change (∏ j, coord k A ι j a) ∉ b.asIdeal ↔ ∀ j, coord k A ι j a ∉ b.asIdeal
  simp [b.isPrime.prod_mem_iff]

end
end ConjectureEGeometry.AffineSymmetricPower
