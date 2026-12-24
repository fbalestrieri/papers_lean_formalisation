import ConjectureEGeometry.MarkedFibre
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Standard étale presentation on a discriminant open

Upon inverting the symmetric discriminant of a coordinate, the marked
coordinate generates the incidence algebra. Its only relation is the
monic characteristic polynomial, whose derivative is invertible there.
-/
open Polynomial AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (i : ι) (a : A)
local notation "B" => ProductAlgebra k A ι
local notation "D" => invariantRing k A ι
local notation "M" => markedRing k A ι i
attribute [local instance] markedAlgebra markedScalars

abbrev discriminantOpen := Localization.Away (discriminant (k := k) (ι := ι) a)
variable (R : Type u) [CommRing R] [Algebra (invariantRing k A ι) R]
local notation "F" => R ⊗[D] M
local notation "T" => R ⊗[D] B
local notation "d₀" => discriminant (k := k) (ι := ι) a
local notation "p₀" => characteristic (k := k) (ι := ι) a
variable (unit : IsUnit (algebraMap (invariantRing k A ι) R (discriminant (k := k) (ι := ι) a)))
abbrev openPolynomial := (p₀).map (algebraMap D R)
local notation "p" => openPolynomial (k := k) (ι := ι) a R

abbrev openRoot : F := 1 ⊗ₜ[D] markedCoordinate k A ι i a
private abbrev rootValue (j : ι) : T := 1 ⊗ₜ[D] coord k A ι j a

private def markInTensor (j : ι) : M →ₐ[D] B where
  toFun y := permute (Equiv.swap i j) y.val
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  commutes' d := d.property _

private def evaluateOpenMark (j : ι) : F →ₐ[R] T :=
  AlgHom.liftEquiv D R M T ((Algebra.TensorProduct.includeRight : B →ₐ[D] T).comp (markInTensor (k := k) (A := A) i j))

private theorem evaluateOpenMark_root (j : ι) :
    evaluateOpenMark (k := k) (A := A) i R j (openRoot (k := k) i a R) = rootValue (k := k) a R j := by
  rw [openRoot, evaluateOpenMark, AlgHom.liftEquiv_tmul, one_smul]
  change 1 ⊗ₜ[D] permute (Equiv.swap i j) (coord k A ι i a) = _
  rw [permute_coord, Equiv.swap_apply_left]

private theorem toTensor_map (Q : D[X]) :
    (Algebra.TensorProduct.includeRight : M →ₐ[D] F) (aeval (markedCoordinate k A ι i a) Q) =
       aeval (openRoot (k := k) i a R) (Q.map (algebraMap D R)) := by
  rw [← Polynomial.aeval_algHom_apply, aeval_def, aeval_def, Polynomial.eval₂_map,
    ← IsScalarTower.algebraMap_eq D R F]
  rfl

private theorem openRoot_relation : aeval (openRoot (k := k) i a R) p = 0 := by
  rw [← toTensor_map]
  suffices rel : aeval (markedCoordinate k A ι i a) p₀ = 0 by rw [rel, map_zero]
  let φ := IsScalarTower.toAlgHom D M B
  apply (show Function.Injective φ from Subtype.val_injective)
  rw [← Polynomial.aeval_algHom_apply, map_zero, aeval_def, ← eval_map, characteristic_map]
  change (∏ j, (X - C (coord k A ι j a))).eval (coord k A ι i a) = 0
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

include unit in
theorem openRoot_surjective : Function.Surjective (aeval (openRoot (k := k) i a R) : R[X] →ₐ[R] F) := by
  let g : R[X] →ₐ[R] F := aeval (openRoot (k := k) i a R)
  let embed : M →ₐ[D] F := Algebra.TensorProduct.includeRight
  have elem (y : M) : embed y ∈ g.range := by
    obtain ⟨Q, hQ⟩ := exists_interpolating_polynomial (k := k) i a y
    have eq : aeval (markedCoordinate k A ι i a) Q = algebraMap D M d₀ * y := by
      let f := IsScalarTower.toAlgHom D M B
      apply (show Function.Injective f from Subtype.val_injective)
      rw [← Polynomial.aeval_algHom_apply, aeval_def, ← eval_map]
      exact hQ
    have h := congrArg embed eq
    change (Algebra.TensorProduct.includeRight : M →ₐ[D] F) _ = embed (_ * _) at h
    rw [toTensor_map, map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply D R F] at h
    obtain ⟨u, hu⟩ := unit
    refine ⟨C (↑(u⁻¹) : R) * Q.map (algebraMap D R), ?_⟩
    change g (C _ * _) = _
    rw [map_mul, show g (C (↑(u⁻¹) : R)) = algebraMap R F ↑(u⁻¹) from aeval_C _ _, show g (Q.map _) = _ from h,
      ← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  intro y
  change y ∈ g.range
  induction y using TensorProduct.induction_on with
  | zero => exact g.range.zero_mem
  | tmul r y => simpa [embed, TensorProduct.smul_tmul'] using g.range.smul_mem (elem y) r
  | add y z hy hz => exact g.range.add_mem hy hz

private theorem map_openPolynomial :
    (p).map (algebraMap R T) = ∏ j : ι, (X - C (rootValue (k := k) a R j)) := by
  let g : B →ₐ[D] T := Algebra.TensorProduct.includeRight
  change ((p₀).map (algebraMap D R)).map (algebraMap R T) = _
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq D R T, ← g.comp_algebraMap, ← Polynomial.map_map, characteristic_map]
  change (∏ j, (X - C (coord k A ι j a))).map g.toRingHom = _
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

include unit in
private theorem isUnit_difference {j l : ι} (hjl : j ≠ l) :
    IsUnit (rootValue (k := k) a R j - rootValue (k := k) a R l) := by
  let g : B →ₐ[D] T := Algebra.TensorProduct.includeRight
  have hu : IsUnit (g (algebraMap D B d₀)) := by
    rw [g.commutes, IsScalarTower.algebraMap_apply D R T]
    exact unit.map (algebraMap R T)
  change IsUnit (g (∏ j : ι, ∏ l ∈ Finset.univ.erase j, (coord k A ι j a - coord k A ι l a))) at hu
  simp only [map_prod, map_sub, IsUnit.prod_iff] at hu
  exact hu j (Finset.mem_univ j) l (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ _⟩)

include unit in
private theorem isCoprime_roots {j l : ι} (hjl : j ≠ l) :
    IsCoprime (X - C (rootValue (k := k) a R j)) (X - C (rootValue (k := k) a R l)) := by
  obtain ⟨u, hu⟩ := isUnit_difference (k := k) a R unit hjl
  let v : T := ↑(u⁻¹)
  have hv : v * (rootValue (k := k) a R j - rootValue (k := k) a R l) = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨-C v, C v, ?_⟩
  calc
    -C v * (X-C (rootValue (k := k) a R j)) + C v * (X-C (rootValue (k := k) a R l))
        = C (v * (rootValue (k := k) a R j - rootValue (k := k) a R l)) := by rw [Polynomial.C_mul, Polynomial.C_sub]; ring
    _ = 1 := by rw [hv, map_one]

variable [Module.Flat (invariantRing k A ι) R]
include unit in
private theorem kernel_polynomial (Q : R[X]) (h : aeval (openRoot (k := k) i a R) Q = 0) : p ∣ Q := by
  let f : R →+* T := algebraMap R T
  have inj : Function.Injective f := Algebra.TensorProduct.includeLeft_injective («R» := (D)) (S := R) (A := R) («B» := (B)) Subtype.val_injective
  apply (Polynomial.map_dvd_map f inj ((characteristic_monic (k := k) (ι := ι) a).map _)).mp
  change (p).map (algebraMap R T) ∣ Q.map (algebraMap R T)
  rw [map_openPolynomial]
  apply Fintype.prod_dvd_of_coprime (fun j l h => isCoprime_roots (k := k) a R unit h)
  intro j
  apply Polynomial.dvd_iff_isRoot.mpr
  have eh := congrArg (evaluateOpenMark (k := k) (A := A) i R j) h
  rw [← Polynomial.aeval_algHom_apply, evaluateOpenMark_root, map_zero] at eh
  exact (eval_map _ _).trans eh

include unit in
def openPresentation :
    AdjoinRoot p ≃ₐ[R] F := by
  let h := openRoot_relation (k := k) i a R
  let φ := AdjoinRoot.liftAlgHom p (Algebra.ofId R F) (openRoot (k := k) i a R) h
  have onMk (Q : R[X]) : φ (AdjoinRoot.mk p Q) = aeval (openRoot (k := k) i a R) Q := rfl
  refine AlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
    exact AdjoinRoot.mk_eq_zero.mpr (kernel_polynomial (k := k) i a R unit Q ((onMk Q).symm.trans hy))
  · intro y
    obtain ⟨Q, hQ⟩ := openRoot_surjective (k := k) i a R unit y
    exact ⟨AdjoinRoot.mk p Q, (onMk Q).trans hQ⟩

private def cofactor : M :=
  ⟨∏ l ∈ Finset.univ.erase i, derivativeFactor (k := k) a l, fun σ hs => by
    rw [map_prod]
    nth_rw 2 [← hs]
    exact Finset.prod_equiv σ (by simp) (fun j _ => permute_factor a σ j)⟩

private theorem derivativeFactor_eq :
    (aeval (markedCoordinate k A ι i a) (p₀).derivative : M).val =
      derivativeFactor (k := k) a i := by
  let f := IsScalarTower.toAlgHom D M B
  change f ((aeval (markedCoordinate k A ι i a)) (p₀).derivative) = _
  rw [← Polynomial.aeval_algHom_apply, aeval_def, ← eval_map, ← derivative_map, characteristic_map]
  change ((∏ j, (X - C (coord k A ι j a))).derivative.eval (coord k A ι i a)) = _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (coord k A ι j a)) (Finset.mem_univ i)]
  simp [Polynomial.derivative_mul, Polynomial.eval_prod, derivativeFactor, coord]

omit [Module.Flat D R] in
include unit in
private theorem isUnit_openDerivative :
    IsUnit (aeval (openRoot (k := k) i a R) (p).derivative) := by
  let y : M := aeval (markedCoordinate k A ι i a) (p₀).derivative
  have eq : algebraMap D M d₀ = y * cofactor (k := k) i a := by
    apply Subtype.ext
    change (∏ j : ι, derivativeFactor (k := k) a j) = y.val * _
    rw [show y.val = derivativeFactor (k := k) a i from derivativeFactor_eq (k := k) i a]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  let embed : M →ₐ[D] F := Algebra.TensorProduct.includeRight
  have h := congrArg embed eq
  rw [AlgHom.commutes, map_mul, IsScalarTower.algebraMap_apply D R F] at h
  have unit : IsUnit (embed y) := isUnit_of_dvd_unit ⟨_, h⟩ (unit.map (algebraMap R F))
  change IsUnit (aeval _ ((p₀).map _).derivative)
  rw [derivative_map, ← toTensor_map]
  exact unit

private theorem etale_of_monic_derivative_unit {U : Type u} [CommRing U]
    (Q : U[X]) (hQ : Q.Monic) (unit : IsUnit (AdjoinRoot.mk Q Q.derivative)) :
    Algebra.Etale U (AdjoinRoot Q) := by
  let P : StandardEtalePair U := ⟨Q,hQ,Q.derivative,1,0,1,by simp⟩
  let u := AdjoinRoot.mk Q Q.derivative
  let e : P.Ring ≃ₐ[U] AdjoinRoot Q := P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (AdjoinRoot Q) (Localization.Away u) u unit).symm.restrictScalars U)
  exact Algebra.Etale.of_equiv e

include unit in
/-- On every discriminant principal open the marked incidence projection is
finite étale, including over points with non-split residue fields. -/
theorem finiteEtale_of_discriminant_unit :
    Module.Finite R F ∧ Algebra.Etale R F := by
  let e := openPresentation (k := k) i a R unit
  have mon : (p).Monic := (characteristic_monic (k := k) (ι := ι) a).map _
  haveI : Module.Finite R (AdjoinRoot p) := mon.finite_adjoinRoot
  have u : IsUnit (AdjoinRoot.mk p (p).derivative) := by
    have hu := (isUnit_openDerivative (k := k) i a R unit).map e.symm
    rw [← show e (AdjoinRoot.mk p (p).derivative) = aeval (openRoot (k := k) i a R) (p).derivative from rfl,
      e.symm_apply_apply] at hu
    exact hu
  haveI : Algebra.Etale R (AdjoinRoot p) := etale_of_monic_derivative_unit p mon u
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Algebra.Etale.of_equiv e⟩

include unit in
theorem finrank_of_discriminant_unit [Nontrivial R] :
    Module.finrank R F = Fintype.card ι := by
  let e := openPresentation (k := k) i a R unit
  letI : Nontrivial D := (algebraMap D R).domain_nontrivial
  haveI : Nontrivial B := (show Function.Injective (algebraMap D B) from Subtype.val_injective).nontrivial
  have mon := characteristic_monic (k := k) (ι := ι) a
  let b := (AdjoinRoot.powerBasis' (mon.map (algebraMap D R))).basis
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact (mon.natDegree_map _).trans (characteristic_degree (k := k) (ι := ι) a)

section PrincipalOpen
local notation "Rδ" => discriminantOpen (k := k) (ι := ι) a
local notation "Mδ" => Rδ ⊗[D] M

/-- The pullback of the marked projection to the principal open D(δ). -/
abbrev discriminantProjection := Spec.map (CommRingCat.ofHom (algebraMap Rδ Mδ))

theorem discriminantProjection_finite_etale :
    IsFinite (discriminantProjection (k := k) i a) ∧ Etale (discriminantProjection (k := k) i a) := by
  have h := finiteEtale_of_discriminant_unit (k := k) i a Rδ (IsLocalization.Away.algebraMap_isUnit d₀)
  exact ⟨(IsFinite.SpecMap_iff _).mpr ((RingHom.finite_algebraMap).mpr h.1),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr h.2)⟩

/-- Identification with the categorical pullback square of actual affine schemes. -/
def discriminantPullbackIso :
    Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap D Rδ))) (markedProjection k A ι i) ≅
      Spec (.of Mδ) := pullbackSpecIso D Rδ M

@[reassoc] theorem discriminantPullbackIso_projection :
    (discriminantPullbackIso (k := k) i a).inv ≫ Limits.pullback.fst _ _ =
      discriminantProjection (k := k) i a := pullbackSpecIso_inv_fst' D Rδ M

end PrincipalOpen

end
end ConjectureEGeometry.AffineSymmetricPower
