import ConjectureE.SheafLift.PolynomialVanishing

/-! # Units in a polynomial ring with one coordinate inverted -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

variable {R A : Type} [CommRing R] [CommRing A]

abbrev onUnits (f : R →+* A) := Units.map f.toMonoidHom

theorem unit_away [IsDomain R] [Algebra R A] {x : R} (hx : Prime x)
    [IsLocalization.Away x A] (v : Aˣ) (hv : (v : A) = algebraMap R A x) (u : Aˣ) :
    ∃ (a : Rˣ) (m : ℤ), u = onUnits (algebraMap R A) a * v ^ m := by
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj x u.val
  have hu : IsUnit (algebraMap R A b) := by
    rw [← hb,← hv]
    exact u.isUnit.mul (v.isUnit.pow _)
  obtain ⟨r,hr⟩ := (IsLocalization.Away.algebraMap_isUnit_iff x).mp hu
  obtain ⟨t,_,ht⟩ := (dvd_prime_pow hx r).mp hr
  obtain ⟨a,ha⟩ := ht.symm
  refine ⟨a,(t : ℤ) - n,?_⟩
  rw [zpow_sub,zpow_natCast,zpow_natCast,← mul_assoc,← div_eq_mul_inv,eq_comm,div_eq_iff_eq_mul]
  symm
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hv,hb,
    ← ha,map_mul,map_pow,mul_comm]
  rfl

variable {ι : Type}

theorem polynomial_unit (u : (MvPolynomial ι k)ˣ) :
    ∃ a : kˣ, u = onUnits MvPolynomial.C a := by
  obtain ⟨a,ha,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨ha.unit,Units.ext e⟩

theorem coordinate_unit (i : ι) [Algebra (MvPolynomial ι k) A]
    [IsLocalization.Away (MvPolynomial.X (R := k) i) A] (v : Aˣ)
    (hv : (v : A) = algebraMap (MvPolynomial ι k) A (MvPolynomial.X i)) (u : Aˣ) :
    ∃ (a : kˣ) (m : ℤ), u = onUnits ((algebraMap (MvPolynomial ι k) A).comp
      MvPolynomial.C) a * v ^ m := by
  obtain ⟨b,m,he⟩ := unit_away MvPolynomial.X_prime v hv u
  obtain ⟨a,rfl⟩ := polynomial_unit b
  exact ⟨a,m,he⟩

end
end ConjectureE.SheafLift.Projective
