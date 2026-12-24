import ConjectureE.ProjectiveSpace.AffineCoordinates

/-! # The universal point of a standard projective chart -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.AuxiliaryProduct HomogeneousLocalization
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] {n : ℕ}

local notation "G" => projGrading k n
local notation "Xv" j:arg => MvPolynomial.X (R := k) j
variable (i : Fin (n+1))

abbrev chartRing (k : Type) [Field k] {n : ℕ} (i : Fin (n+1)) :=
  Away (projGrading k n) (MvPolynomial.X i)

def coordinate (k : Type) [Field k] {n : ℕ} (i j : Fin (n+1)) : chartRing k i :=
  Away.isLocalizationElem (𝒜 := projGrading k n) (MvPolynomial.isHomogeneous_X k i)
    (MvPolynomial.isHomogeneous_X k j)

theorem coordinate_self : coordinate k i i = 1 := by
  apply val_injective
  simp only [coordinate,Away.isLocalizationElem,Away.val_mk,val_one]
  exact Localization.mk_self (S := Submonoid.powers (Xv i)) ⟨(Xv i)^1,1,rfl⟩

abbrev locMap (k : Type) [Field k] {n : ℕ} (i : Fin (n+1)) :=
  algebraMap (MvPolynomial (Fin (n+1)) k) (Localization.Away (MvPolynomial.X (R := k) i))

abbrev fractionMap (k : Type) [Field k] {n : ℕ} (i : Fin (n+1)) :=
  algebraMap (chartRing k i) (Localization.Away (MvPolynomial.X (R := k) i))

theorem fractionMap_constant (r : k) :
    fractionMap k i (chartConstants k i r) = locMap k i (MvPolynomial.C r) := by
  simp only [fractionMap,chartConstants,RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,fromZeroRingHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,val_mk]
  exact Localization.mk_one_eq_algebraMap _

theorem fractionMap_coordinate (j : Fin (n+1)) :
    locMap k i (Xv j) = locMap k i (Xv i) * fractionMap k i (coordinate k i j) := by
  rw [mul_comm]
  simp only [fractionMap,coordinate,HomogeneousLocalization.algebraMap_apply,
    Away.isLocalizationElem,Away.val_mk,Localization.mk_eq_mk',pow_one]
  exact (IsLocalization.mk'_spec (Localization.Away (Xv i))
    (Xv j) (⟨Xv i,1,pow_one _⟩ : Submonoid.powers (Xv i))).symm

theorem loc_fractionEval (h : IsUnit (locMap k i (Xv i))) :
    fractionEval (locMap k i) h = fractionMap k i := by
  have he : Localization.awayLift (locMap k i) (Xv i) h = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (.powers (Xv i))
    apply RingHom.ext
    intro t
    rw [RingHom.comp_apply,Localization.awayLift,IsLocalization.Away.lift_eq]
    rfl
  rw [fractionEval,he]
  rfl

theorem coordinate_eval (h : IsUnit (MvPolynomial.eval₂Hom (chartConstants k i)
    (coordinate k i) (Xv i))) :
    fractionEval (MvPolynomial.eval₂Hom (chartConstants k i) (coordinate k i)) h =
      RingHom.id _ := by
  let r := fractionMap k i
  let c := r.comp (chartConstants k i)
  let v := r ∘ coordinate k i
  let w := fun j : Fin (n+1) => locMap k i (Xv j)
  have he : r.comp (MvPolynomial.eval₂Hom (chartConstants k i) (coordinate k i)) =
      MvPolynomial.eval₂Hom c v := MvPolynomial.ringHom_ext (by simp [c]) (by simp [v])
  have hg : MvPolynomial.eval₂Hom c w = locMap k i := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (by simp [w])
    rw [MvPolynomial.eval₂Hom_C]
    exact fractionMap_constant i a
  have hv : IsUnit (MvPolynomial.eval₂Hom c v (Xv i)) := he ▸ h.map r
  have hw : IsUnit (MvPolynomial.eval₂Hom c w (Xv i)) := by
    rw [hg]
    exact IsLocalization.Away.algebraMap_isUnit _
  have aux := fractionEval_scaled c v w (locMap k i (Xv i)) (fractionMap_coordinate i) hv hw
  have H : r.comp (fractionEval (MvPolynomial.eval₂Hom (chartConstants k i)
      (coordinate k i)) h) = r := by
    simp only [fractionEval_natural,he,aux,hg,loc_fractionEval,r]
  apply RingHom.ext
  intro t
  exact val_injective _ (DFunLike.congr_fun H t)

theorem universal_coordinate :
    affinePoint (chartConstants k i) (coordinate k i) i (coordinate_self i) =
      Proj.awayι G (Xv i) (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one := by
  rw [affinePoint,onChart,coordinate_eval,show CommRingCat.ofHom (RingHom.id (chartRing k i)) =
    𝟙 _ from rfl,Spec.map_id,Category.id_comp]

def ones (k : Type) [Field k] (n : ℕ) : Spec (.of k) ⟶ Proj (projGrading k n) :=
  affinePoint (RingHom.id k) (fun _ => 1) 0 rfl

theorem ones_at :
    affinePoint (RingHom.id k) (fun _ => 1) i rfl = ones k n :=
  affinePoint_scaled _ _ _ 1 (fun _ => (one_mul _).symm) i 0 rfl rfl

def onesEval (k : Type) [Field k] {n : ℕ} (i : Fin (n+1)) : chartRing k i →+* k :=
  fractionEval (MvPolynomial.eval₂Hom (RingHom.id k) (fun _ => 1))
    (t := MvPolynomial.X i) (by rw [MvPolynomial.eval₂Hom_X']; exact isUnit_one)

theorem onesEval_constants : (onesEval k i).comp (chartConstants k i) = RingHom.id _ :=
  fractionEval_constants _ _ _ _

theorem onesEval_coord (j : Fin (n+1)) : onesEval k i (coordinate k i j) = 1 := by
  rw [onesEval,coordinate,fractionEval_ratio i j (by rw [MvPolynomial.eval₂Hom_X']),
    MvPolynomial.eval₂Hom_X']

theorem ones_over :
    Spec.map (CommRingCat.ofHom (onesEval k i)) ≫
      Proj.awayι G (Xv i) (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one = ones k n :=
  ones_at i

end
end ConjectureE.ProjectiveSpace
