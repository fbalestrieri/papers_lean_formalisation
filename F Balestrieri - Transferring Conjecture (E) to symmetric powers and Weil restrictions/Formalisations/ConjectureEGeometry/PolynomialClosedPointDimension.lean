import ConjectureEGeometry.PrincipalBaseChangeAffineDimension
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.NoetherNormalization

/-! # Heights of closed points over a field

Projection along the last variable contracts a maximal polynomial ideal to a maximal
ideal and reduces its height by one. Noether normalization and going down transport
this formula to every integral affine variety of finite type.
-/

namespace ConjectureEGeometry.CorrespondenceCycles

/-- Every closed point of affine n-space has height n over an arbitrary field. -/
theorem height_maximal_mvPolynomial (k : Type*) [Field k] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) k)) [p.IsMaximal] : p.height = n := by
  induction n with
  | zero =>
    have h := p.height_le_ringKrullDim_of_isPrime
    have hz : (p.height : WithBot ℕ∞) ≤ 0 := by
      simpa [ringKrullDim_eq_zero_of_field] using h
    exact le_antisymm (WithBot.coe_le_coe.mp hz) (by simp)
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let P := p.map e
    haveI : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let c := P.comap Polynomial.C
    haveI : c.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    haveI : P.LiesOver c := ⟨rfl⟩
    calc
      p.height = P.height := (e.height_map p).symm
      _ = c.height + 1 := Polynomial.height_eq_height_add_one c P
      _ = n.succ := by rw [ih c]; simp

/-- Integral extensions with going down preserve the height of every prime under contraction. -/
theorem height_comap_integral_goingDown (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [Algebra.HasGoingDown R A] (p : Ideal A) [p.IsPrime] :
    p.height = (p.comap (algebraMap R A)).height := by
  let c := PrimeSpectrum.comap (algebraMap R A)
  have strict : StrictMono c := fun x y h =>
    Ideal.IsIntegral.comap_lt_comap (R := R) (I := x.asIdeal) (J := y.asIdeal) h
  have lift (x : PrimeSpectrum A) (y : PrimeSpectrum R) (h : y < c x) :
      ∃ z, z < x ∧ c z = y := by
    haveI : x.asIdeal.LiesOver (c x).asIdeal := ⟨rfl⟩
    obtain ⟨z, hz, hprime, lies⟩ := Ideal.exists_ideal_lt_liesOver_of_lt x.asIdeal
      (show y.asIdeal < (c x).asIdeal from h)
    exact ⟨⟨z, hprime⟩, hz, PrimeSpectrum.ext lies.over.symm⟩
  let x : PrimeSpectrum A := ⟨p, inferInstance⟩
  exact x.height_eq_orderHeight.trans
    ((Order.height_eq_of_strictMono c strict lift x).trans (c x).height_eq_orderHeight.symm)

/-- In an affine finite-type integral k-scheme the local dimension at any closed point
equals the dimension of the scheme. No separability or rationality of the point is needed. -/
theorem height_maximal_finiteType_domain (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsMaximal] :
    (p.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, inj, fg⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  letI : Algebra R A := g.toRingHom.toAlgebra
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  haveI : Algebra.IsIntegral R A := ⟨fg.to_isIntegral⟩
  let c := p.comap (algebraMap R A)
  haveI : c.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal p
  have h : p.height = c.height := height_comap_integral_goingDown R A p
  rw [h, height_maximal_mvPolynomial k n c,
    PrincipalBaseChange.ringKrullDim_of_integral_injective _ inj fg.to_isIntegral]
  simp [ringKrullDim_eq_zero_of_field]

end ConjectureEGeometry.CorrespondenceCycles
