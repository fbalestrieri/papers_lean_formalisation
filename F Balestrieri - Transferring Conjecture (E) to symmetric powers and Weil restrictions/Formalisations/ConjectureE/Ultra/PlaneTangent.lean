import ConjectureE.Ultra.PlaneHeight

/-! # The tangent vector field over the coefficient field -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

def separant := aeval b.gen (derivative b.minpolyGen)

theorem separant_ne [CharZero F] [Nontrivial R] : separant b ≠ 0 := by
  have hd : 0 < b.minpolyGen.natDegree := b.natDegree_minpolyGen.symm ▸ b.dim_pos
  have h : derivative b.minpolyGen ≠ 0 := by
    intro he
    have H := coeff_derivative b.minpolyGen (b.minpolyGen.natDegree-1)
    rw [he,coeff_zero,Nat.sub_add_cancel hd,b.minpolyGen_monic.coeff_natDegree,one_mul,
      ← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd] at H
    exact (Nat.cast_ne_zero.mpr hd.ne') H.symm
  intro hz
  have he := b.dim_le_natDegree_of_root h hz
  have hn := natDegree_derivative_lt hd.ne'
  rw [b.natDegree_minpolyGen] at hn
  exact hn.not_ge he

variable [Nontrivial R]

theorem relation_dvd (P : F[X][X]) (h : aeval b.gen P = 0) : b.minpolyGen ∣ P := by
  apply (modByMonic_eq_zero_iff_dvd b.minpolyGen_monic).mp
  by_contra hn
  have he := b.dim_le_natDegree_of_root hn ((aeval_modByMonic_eq_self_of_root b.aeval_minpolyGen).trans h)
  have ne : b.minpolyGen ≠ 1 := by
    intro ht
    have H := b.aeval_minpolyGen
    rw [ht,map_one] at H
    exact one_ne_zero H
  have lt := natDegree_modByMonic_lt P b.minpolyGen_monic ne
  rw [b.natDegree_minpolyGen] at lt
  exact lt.not_ge he

variable [Algebra F R] [IsScalarTower F F[X] R]

/-- Apply the vector field (P_y, -P_x) on the polynomial ring and
descend it to the quotient by the equation P. -/
theorem tangent : ∃ D : Derivation F R R, D (x F R) = separant b := by
  letI : Differential F[X] := ⟨derivative'.restrictScalars ℤ⟩
  let P := b.minpolyGen
  let δ : Derivation ℤ F[X][X] F[X][X] := derivative P • Differential.mapCoeffs -
    Differential.mapCoeffs P • derivative'.restrictScalars ℤ
  have h : δ P = 0 := by
    change derivative P * Differential.mapCoeffs P -
      Differential.mapCoeffs P * derivative P = 0
    rw [mul_comm,sub_self]
  let q := (aeval b.gen : F[X][X] →ₐ[F[X]] R).toRingHom.toIntAlgHom
  have surj : Function.Surjective q := fun a => by
    obtain ⟨P,hP⟩ := b.exists_eq_aeval' a
    exact ⟨P,hP.symm⟩
  have hd : ∀ P, q P = 0 → q (δ P) = 0 := by
    intro Q hP
    obtain ⟨G,he⟩ := relation_dvd b Q hP
    have hF : q P = 0 := b.aeval_minpolyGen
    change Q = P*G at he
    rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,h,mul_zero,add_zero,map_mul,hF,zero_mul]
  have hx : q (C X) = x F R := aeval_C _ _
  let d := Derivation.liftOfSurjective (d := δ) surj hd
  have hc (a : F) : d (algebraMap F R a) = 0 := by
    have e : q (C (C a)) = algebraMap F R a :=
      (aeval_C b.gen (C a)).trans (base_C a)
    dsimp only [d]
    rw [← e,Derivation.liftOfSurjective_apply]
    have H : δ (C (C a)) = 0 := by
      simp only [δ,Derivation.coe_sub,Pi.sub_apply,Derivation.coe_smul,Pi.smul_apply,
        Differential.mapCoeffs_C,Derivation.restrictScalars_apply,derivative'_apply,derivative_C,
        smul_eq_mul,mul_zero,sub_zero]
      change derivative P * C (derivative (C a)) = 0
      rw [derivative_C,map_zero,mul_zero]
    rw [H,map_zero]
  let L : R →ₗ[F] R := {
    toFun := d
    map_add' := map_add d
    map_smul' := fun a r => by
      change d (a • r) = a • d r
      rw [Algebra.smul_def,Algebra.smul_def,d.leibniz,hc,smul_zero,add_zero,smul_eq_mul] }
  refine ⟨Derivation.mk' L d.leibniz,?_⟩
  change Derivation.liftOfSurjective (d := δ) surj hd (x F R) = _
  rw [← hx,Derivation.liftOfSurjective_apply]
  have H : δ (C X) = derivative P := by
    simp only [δ,Derivation.coe_sub,Pi.sub_apply,Derivation.coe_smul,Pi.smul_apply,
      Differential.mapCoeffs_C,Derivation.restrictScalars_apply,derivative'_apply,derivative_C,
      smul_eq_mul,mul_zero,sub_zero]
    change derivative P * C (derivative X) = _
    rw [derivative_X,map_one,mul_one]
  rw [H]
  rfl

end Plane
end
end ConjectureE.Ultra
