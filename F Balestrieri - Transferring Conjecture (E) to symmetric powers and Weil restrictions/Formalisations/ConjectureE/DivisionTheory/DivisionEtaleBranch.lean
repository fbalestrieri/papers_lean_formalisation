import ConjectureE.ComparisonTheory.DerivativeLift
import ConjectureE.ComparisonTheory.GenericAlgebraic
import ConjectureE.GeometricCohomology.Jets.Tangent

/-! # A differential criterion over an étale coordinate domain -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open GeometricCohomology GeometricCohomology.Lefschetz ComparisonTheory.Branch
variable {ι : Type} [CharZero k]
local notation "Poly" => MvPolynomial ι k
theorem polynomial_stable (J : Ideal (MvPolynomial ι k)) (h : Stable k J)
    (hne : J ≠ ⊥) : J = ⊤ := by
  classical
  obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let P (n : ℕ) := ∃ f ∈ J, f ≠ 0 ∧ f.totalDegree = n
  have hex : ∃ n, P n := ⟨_,p,hp,hpn,rfl⟩
  obtain ⟨f,hf,hfn,e⟩ := Nat.find_spec hex
  have hd (i : ι) : MvPolynomial.pderiv i f = 0 := by
    by_contra ht
    have H := Nat.find_min' hex (show P (MvPolynomial.pderiv i f).totalDegree from
      ⟨_,h _ _ hf,ht,rfl⟩)
    exact (Jet.lower_relation ht).not_ge (e.symm ▸ H)
  have hc := Jet.constant_of_partials f hd
  have h0 : MvPolynomial.coeff 0 f ≠ 0 := fun h => hfn (hc.trans (by rw [h,map_zero]))
  exact Ideal.eq_top_of_isUnit_mem J hf (hc.symm ▸ (isUnit_iff_ne_zero.mpr h0).map MvPolynomial.C)

variable [IsDomain S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.Etale (MvPolynomial ι k) S]

include ι in
theorem etale_stable {J : Ideal S} (h : Stable k J) (hne : J ≠ ⊥) : J = ⊤ := by
  let I := J.comap (algebraMap Poly S)
  have he : Stable k I := by
    intro δ a ha
    obtain ⟨d,hd⟩ := lift_etale (S := S) δ
    change algebraMap Poly S (δ a) ∈ J
    rw [← hd]
    exact h _ _ ha
  have hn : I ≠ ⊥ := by
    obtain ⟨s,hs,hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    haveI : Algebra.IsAlgebraic Poly S := ComparisonTheory.Curves.algebraic_of_etale
    obtain ⟨x,hx,hx'⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Poly) s).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hs0)
    have ht : x ∈ I := J.mem_of_dvd hx' hs
    exact fun h => hx (show x ∈ (⊥ : Ideal Poly) from h ▸ ht)
  have h1 : (1 : Poly) ∈ I := by rw [polynomial_stable I he hn]; trivial
  exact Ideal.eq_top_of_isUnit_mem J h1 (isUnit_one.map _)

end
end ConjectureE.DivisionTheory.Division
