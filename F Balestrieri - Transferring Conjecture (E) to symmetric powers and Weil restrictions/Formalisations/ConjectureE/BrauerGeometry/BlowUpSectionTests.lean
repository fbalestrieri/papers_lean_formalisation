import ConjectureE.BrauerGeometry.BlowUpGenerators
import Hironaka.Scheme.BlowUp.Glue.Global

/-! # Local divisibility and generation tests for sections on the blow-up -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.SymmetricPowerCharts
namespace ConjectureE.BrauerGeometry.BlowUp
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open ProjectiveSpace Scheme.IdealSheafData
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n : ℕ} {X Y : Scheme.{0}}
    (j : X ⟶ Proj (projGrading k n)) [IsAffineHom j] (K : X.IdealSheafData)

theorem section_dvd (U : X.affineOpens) (a b : Γ(X,U))
    (h : ∀ x : X, ∀ hx : x ∈ U.val,
      X.presheaf.germ U.val x hx a ∣ X.presheaf.germ U.val x hx b) : a ∣ b := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro P hp
  have H : ∃ x : U.val, (U.property.primeIdealOf x).asIdeal = P := by
    let t : Spec Γ(X,U) := ⟨P,hp.isPrime⟩
    refine ⟨U.property.isoSpec.inv t,?_⟩
    rw [IsAffineOpen.primeIdealOf,← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    rfl
  obtain ⟨x,rfl⟩ := H
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := U.property.isLocalization_stalk x
  let p := (U.property.primeIdealOf x).asIdeal
  let e := IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x.val) (Localization.AtPrime p)
  rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  have he := map_dvd e (h x.val x.property)
  change e (algebraMap Γ(X,U) (X.presheaf.stalk x.val) a) ∣
    e (algebraMap Γ(X,U) (X.presheaf.stalk x.val) b) at he
  rwa [e.commutes,e.commutes] at he

theorem regular_generator {R : Type} [CommRing R] {a b : R} (ha : a ∈ nonZeroDivisors R)
    (h : Ideal.span {a} = Ideal.span {b}) : b ∈ nonZeroDivisors R := by
  have hd : b ∣ a := Ideal.mem_span_singleton.mp (h ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨c,rfl⟩ := hd
  have H (z : R) (hz : b*z = 0) : z = 0 := by
    apply (mul_cancel_left_mem_nonZeroDivisors ha).mp
    rw [mul_zero,mul_right_comm,hz,zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨H,fun z hz => H z (by rwa [mul_comm])⟩

theorem generator_unit {R : Type} [CommRing R] {J : Ideal R} {a s : R}
    (ha : a ∈ J) (h : J = Ideal.span {s*a}) (hr : s*a ∈ nonZeroDivisors R) :
    IsUnit s := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (h ▸ ha : a ∈ Ideal.span {s*a})
  apply isUnit_of_mul_isUnit_left (y := c)
  have he : s*c = 1 := (mul_cancel_right_mem_nonZeroDivisors hr).mp (by
    calc
      _ = s * (s*a*c) := by ring
      _ = _ := by rw [← hc,one_mul])
  rw [he]
  exact isUnit_one

theorem stalk_regular (x : K.blowUp) {a : K.blowUp.presheaf.stalk x}
    (h : K.exceptionalDivisor.stalkIdeal x = Ideal.span {a}) :
    a ∈ nonZeroDivisors (K.blowUp.presheaf.stalk x) := by
  obtain ⟨_,hg,hg'⟩ :=
    (blowUp.isInvertible_comap_π K).exists_mem_nonZeroDivisors_stalkIdeal_eq_span x
  exact regular_generator hg (hg'.symm.trans h)

theorem stalk_unit (x : K.blowUp) {s a : K.blowUp.presheaf.stalk x}
    (ha : a ∈ K.exceptionalDivisor.stalkIdeal x) :
    K.exceptionalDivisor.stalkIdeal x = Ideal.span {s*a} ↔
      IsUnit s ∧ K.exceptionalDivisor.stalkIdeal x = Ideal.span {a} := by
  constructor
  · intro h
    have hu := generator_unit ha h (stalk_regular K x h)
    exact ⟨hu,h.trans (Ideal.span_singleton_mul_left_unit hu _)⟩
  rintro ⟨hu,h⟩
  rwa [Ideal.span_singleton_mul_left_unit hu]

end
end ConjectureE.BrauerGeometry.BlowUp
