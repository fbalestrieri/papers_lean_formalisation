import ConjectureE.GeometricCohomology.Jets.Exclusion

/-! # Smoothness of an affine coordinate system with independent derivatives -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveSpace
open ConjectureEGeometry.AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)} {i l : Fin (n+1)}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open Hypersurface Monic.Parameters SmoothDimension
open scoped KaehlerDifferential TensorProduct

local notation "Rng" => MvPolynomial (Fin r) k

section SmoothCoordinates
open KaehlerDifferential

variable [Algebra k A]

theorem split_coordinates [Algebra (MvPolynomial (Fin r) k) A] [IsScalarTower k Rng A]
    (δ : Fin r → Derivation k A A)
    (h : ∀ i j, δ i (algebraMap Rng A (MvPolynomial.X j)) = if i = j then 1 else 0) :
    ∃ l, l ∘ₗ mapBaseChange k Rng A = LinearMap.id := by
  let b := (mvPolynomialBasis k (Fin r)).baseChange A
  let l := ∑ i, (δ i).liftKaehlerDifferential.smulRight (b i)
  refine ⟨l,b.ext fun j => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.id_apply,show b j = _ from Module.Basis.baseChange_apply ..,
    mvPolynomialBasis_apply,mapBaseChange_tmul,KaehlerDifferential.map_D,one_smul]
  simp [l,LinearMap.sum_apply,Derivation.liftKaehlerDifferential_comp_D,h,ite_smul,b]

theorem smooth_of_derivations [Algebra.Smooth k A] (f : Fin r → A)
    (δ : Fin r → Derivation k A A) (h : ∀ i j, δ i (f j) = if i = j then 1 else 0) :
    Smooth (sp (aeval (R := k) f).toRingHom) := by
  letI := (aeval (R := k) f).toRingHom.toAlgebra
  haveI : IsScalarTower k Rng A :=
    IsScalarTower.of_algebraMap_eq fun t => ((aeval (R := k) f).commutes t).symm
  haveI : Algebra.FinitePresentation Rng A :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k Rng A
  haveI : Algebra.FormallySmooth Rng A := by
    apply GenericSmoothness.smooth_of_split k
    apply split_coordinates δ
    intro i j
    change δ i (aeval f (MvPolynomial.X j)) = _
    rw [aeval_X,h]
  haveI : Algebra.Smooth Rng A := ⟨inferInstance,inferInstance⟩
  rw [sp,HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (inferInstanceAs (Algebra.Smooth Rng A))

end SmoothCoordinates

theorem dimension_of_coordinates [Algebra k A] (f : Fin r → A)
    (δ : Fin r → Derivation k A A) (h : ∀ i j, δ i (f j) = if i = j then 1 else 0)
    (hd : SmoothOfRelativeDimension (m+r) (sp (algebraMap k A))) :
    SmoothOfRelativeDimension m (sp (aeval (R := k) f).toRingHom) := by
  haveI : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom
      (algebraMap k A))).mp (SmoothOfRelativeDimension.smooth (m+r) _))
  haveI := smooth_of_derivations f δ h
  haveI : SmoothOfRelativeDimension r (ground (Fin r) k) := by
    simpa only [Fintype.card_fin] using polynomial_dimension k (Fin r)
  let g := sp (aeval (R := k) f).toRingHom
  have he : g ≫ ground (Fin r) k = sp (algebraMap k A) := by
    rw [show g = _ from rfl,ground,sp_comp]
    exact congrArg sp (aeval (R := k) f).comp_algebraMap
  apply source_local (@SmoothOfRelativeDimension m)
  intro x
  obtain ⟨V,i,n,hi,⟨y,hy⟩,hn⟩ := local_dimension g x
  have H := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+r)) hd i
  rw [← he,← Category.assoc] at H
  have hnr : n + r = m + r := dimension_unique _ y (smoothOfRelativeDimension_comp
    n r (i ≫ g) (ground (Fin r) k)) H
  have e := Nat.add_right_cancel hnr
  exact ⟨_,i,hi,⟨y,hy⟩,e ▸ hn⟩

theorem normalize_derivations [Algebra k A] (f : Fin r → A)
    (δ : Fin r → Derivation k A A) (M : Matrix (Fin r) (Fin r) A)
    (hM : ∀ i j, M i j = δ i (f j)) (hd : IsUnit M.det) :
    ∃ ε : Fin r → Derivation k A A, ∀ i j, ε i (f j) = if i = j then 1 else 0 := by
  refine ⟨fun i => ∑ j, M⁻¹ i j • δ j,fun i j => ?_⟩
  let eval : Derivation k A A →+ A := {
    toFun D := D (f j)
    map_zero' := rfl
    map_add' _ _ := rfl }
  change eval (∑ l, _ • δ l) = _
  rw [map_sum]
  have h : (M⁻¹ * M) i j = if i = j then 1 else 0 := by
    rw [Matrix.nonsing_inv_mul _ hd,Matrix.one_apply]
  rw [← h,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hM]
  rfl

theorem dimension_at_coordinates [Algebra k A] (e : A →ₐ[k] k) (f : Fin r → A)
    (δ : Fin r → Derivation k A A) (h : ∀ i j, e (δ i (f j)) = if i = j then 1 else 0)
    (hd : SmoothOfRelativeDimension (m+r) (sp (algebraMap k A))) :
    DimAt m (sp (aeval (R := k) f).toRingHom) (sp e.toRingHom (IsLocalRing.closedPoint k)) := by
  let M := Matrix.of fun i j => δ i (f j)
  let B := Localization.Away M.det
  let g := algebraMap A B
  haveI : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers M.det)
  have he : e M.det = 1 := by
    have H : M.map e = 1 := by ext i j; simp [M,h,Matrix.one_apply]
    change e.toRingHom M.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact (congrArg Matrix.det H).trans Matrix.det_one
  have hu : IsUnit (M.map g).det := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit _
  choose ε hε using fun i => extend_derivation (B := B) (δ i)
  obtain ⟨D,hD⟩ := normalize_derivations (g ∘ f) ε (M.map g)
    (fun i j => (hε i (f j)).symm) hu
  refine ⟨_,sp g,inferInstance,?_,?_⟩
  · have H := PrimeSpectrum.localization_away_comap_range B M.det
    change PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint k) ∈
      Set.range (PrimeSpectrum.comap g)
    rw [show g = _ from rfl,H]
    exact mt (closed_preimage e.toRingHom _).mp (by change e M.det ≠ 0; rw [he]; exact one_ne_zero)
  · have H := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+r)) hd (sp g)
    rw [sp_comp,show g.comp (algebraMap k A) = algebraMap k B from
      (IsScalarTower.algebraMap_eq k A B).symm] at H
    have hc : g.comp (aeval (R := k) f).toRingHom = (aeval (R := k) (g ∘ f)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro t
        simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
        exact (IsScalarTower.algebraMap_apply k A B t).symm
      · intro i
        simp
    rw [sp_comp,hc]
    exact dimension_of_coordinates _ D hD H

end
end ConjectureE.GeometricCohomology.Jet
