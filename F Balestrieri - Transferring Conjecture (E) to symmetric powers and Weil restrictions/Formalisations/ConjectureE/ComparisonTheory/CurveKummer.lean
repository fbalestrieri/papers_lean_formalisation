import ConjectureE.ComparisonTheory.CurveLine
import ConjectureE.GeometricCohomology.RootTorsor

/-! # Étale roots of regular functions on affine opens -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open Ramification
variable {A B : Type} [CommRing A] [CommRing B]

theorem root_fraction (c : ℂ →+* A) (a : A →+* ℂ) (u v : A)
    (hu : a u ≠ 0) (hv : a v ≠ 0) (hn : 0 < n) :
    ∃ (B : CommRingCat.{0}) (b : A →+* B) (t : B) (y : B →+* ℂ),
      Etale (sp b) ∧ y.comp b = a ∧ IsUnit (b u) ∧ IsUnit t ∧ b u * t ^ n = b v := by
  let R := Localization.Away (u * v)
  let r := algebraMap A R
  have hh : IsUnit (a (u * v)) := isUnit_iff_ne_zero.mpr (by rw [map_mul]; exact mul_ne_zero hu hv)
  let x : R →+* ℂ := IsLocalization.Away.lift _ hh
  haveI : Nontrivial R := ⟨0,1,fun e => zero_ne_one (α := ℂ)
    ((map_zero x).symm.trans ((congrArg x e).trans (map_one x)))⟩
  letI : Algebra ℂ R := (r.comp c).toAlgebra
  have H : IsUnit (r u * r v) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨h₁,h₂⟩ := IsUnit.mul_iff.mp H
  let s : R := (↑h₁.unit⁻¹ : R) * r v
  have hs : IsUnit s := (Units.isUnit _).mul h₂
  let B := cover s n
  let f := algebraMap R B
  have hf : Etale (sp f) := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom f)).mpr (RingHom.etale_algebraMap.mpr
      (SheafLift.Purity.etale_root (k := ℂ) hs hn).1)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x s) hn
  refine ⟨.of B,f.comp r,Ramification.coordinate s n,fromRoot x z hz,?_,?_,
    h₁.map f,unit_coordinate hs hn,?_⟩
  · rw [← sp_comp]
    haveI : IsOpenImmersion (sp r) := IsOpenImmersion.of_isLocalization (u*v)
    exact inferInstance
  · rw [← RingHom.comp_assoc,fromRoot_comp]
    exact IsLocalization.Away.lift_comp _ hh
  rw [power_coordinate,RingHom.comp_apply,RingHom.comp_apply,← map_mul]
  exact congrArg f (by unfold s; rw [← mul_assoc,h₁.mul_val_inv,one_mul])

end
end ConjectureE.ComparisonTheory.Curve
