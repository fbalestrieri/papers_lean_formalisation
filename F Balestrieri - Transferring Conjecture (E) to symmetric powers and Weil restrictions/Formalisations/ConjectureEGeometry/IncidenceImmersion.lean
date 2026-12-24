import ConjectureEGeometry.DiscriminantOpen

/-! # Closed immersion of the marked incidence in the relative product

The map to the product with the original chart records the marked coordinate.
After inverting its discriminant this single coordinate generates the whole
finite étale marked algebra, so the incidence is a closed subscheme of the product.
-/
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (i : ι) (a : A)
local notation "D" => invariantRing k A ι
local notation "M" => markedRing k A ι i
attribute [local instance] markedAlgebra markedScalars
variable (R : Type u) [CommRing R] [Algebra k R] [Algebra (invariantRing k A ι) R]
    [IsScalarTower k (invariantRing k A ι) R]
local notation "F" => R ⊗[D] M

def coordinateOnMarked : A →ₐ[k] F where
  toFun x := 1 ⊗ₜ[D] markedCoordinate k A ι i x
  map_zero' := by simp
  map_one' := by simp [Algebra.TensorProduct.one_def]
  map_add' _ _ := by simp [TensorProduct.tmul_add]
  map_mul' _ _ := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  commutes' r := by
    rw [AlgHom.commutes]
    have eq : algebraMap k M r = algebraMap D M (algebraMap k D r) := rfl
    rw [eq]
    change (Algebra.TensorProduct.includeRight : M →ₐ[D] F) (algebraMap D M (algebraMap k D r)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply D R F, ← IsScalarTower.algebraMap_apply k D R]
    rfl

/-- Coordinate homomorphism of the relative incidence graph. -/
def incidenceGraphHom : (R ⊗[k] A) →ₐ[R] F :=
  AlgHom.liftEquiv k R A F (coordinateOnMarked (k := k) (A := A) i R)

theorem incidenceGraphHom_surjective (unit : IsUnit (algebraMap D R (discriminant (k := k) (ι := ι) a))) :
    Function.Surjective (incidenceGraphHom (k := k) (A := A) i R) := by
  let h := incidenceGraphHom (k := k) (A := A) i R
  let x : R ⊗[k] A := 1 ⊗ₜ[k] a
  have hx : h x = openRoot (k := k) i a R := by
    change (AlgHom.liftEquiv k R A F _) (1 ⊗ₜ[k] a) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    rfl
  intro b
  obtain ⟨Q, hQ⟩ := openRoot_surjective (k := k) i a R unit b
  exact ⟨Polynomial.aeval x Q, (Polynomial.aeval_algHom_apply h x Q).symm.trans (hx ▸ hQ)⟩

abbrev incidenceGraph := Spec.map (CommRingCat.ofHom (incidenceGraphHom (k := k) (A := A) i R).toRingHom)

/-- On every discriminant chart the marked family embeds as a closed subscheme over the base. -/
theorem incidenceGraph_isClosedImmersion (unit : IsUnit (algebraMap D R (discriminant (k := k) (ι := ι) a))) :
    IsClosedImmersion (incidenceGraph (k := k) (A := A) i R) :=
  IsClosedImmersion.spec_of_surjective _ (incidenceGraphHom_surjective i a R unit)

@[reassoc] theorem incidenceGraph_overBase :
    incidenceGraph (k := k) (A := A) i R ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] A))) =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
  rw [incidenceGraph, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (incidenceGraphHom (k := k) (A := A) i R).comp_algebraMap

/-- The incidence as a morphism to the categorical product of the discriminant chart and Spec A over k. -/
abbrev incidenceInProduct := incidenceGraph (k := k) (A := A) i R ≫ (pullbackSpecIso k R A).inv

theorem incidenceInProduct_isClosedImmersion (unit : IsUnit (algebraMap D R (discriminant (k := k) (ι := ι) a))) :
    IsClosedImmersion (incidenceInProduct (k := k) (A := A) i R) := by
  letI := incidenceGraph_isClosedImmersion i a R unit
  exact inferInstanceAs (IsClosedImmersion (incidenceGraph (k := k) (A := A) i R ≫ (pullbackSpecIso k R A).inv))

@[reassoc] theorem incidenceInProduct_fst :
    incidenceInProduct (k := k) (A := A) i R ≫ Limits.pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
  rw [incidenceInProduct, Category.assoc, pullbackSpecIso_inv_fst', incidenceGraph_overBase]

theorem incidenceInProduct_snd :
    incidenceInProduct (k := k) (A := A) i R ≫ Limits.pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (coordinateOnMarked (k := k) (A := A) i R).toRingHom) := by
  rw [incidenceInProduct, Category.assoc, pullbackSpecIso_inv_snd, incidenceGraph, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x
  change (incidenceGraphHom (k := k) (A := A) i R) ((1 : R) ⊗ₜ[k] x) = _
  rw [incidenceGraphHom, AlgHom.liftEquiv_tmul, one_smul]
  rfl

/-- On the basic open of the symmetric power itself this is a closed incidence graph. -/
theorem discriminantIncidenceInProduct_isClosedImmersion :
    IsClosedImmersion (incidenceInProduct (k := k) (A := A) i (discriminantOpen (k := k) (ι := ι) a)) :=
  incidenceInProduct_isClosedImmersion i a _ (IsLocalization.Away.algebraMap_isUnit _)

end
end ConjectureEGeometry.AffineSymmetricPower
