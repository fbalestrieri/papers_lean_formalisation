import ConjectureE.Implicit.ImplicitSystem

/-! # Implicit equations with coefficients in a free algebra -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R S F I : Type} [CommRing R] [CommRing S] [Field F] [Fintype I] [DecidableEq I]

/-- Linear coefficient at the origin. -/
def linear (i : I) (p : MvPolynomial I S) := constantCoeff (pderiv i p)

omit [Fintype I] in
theorem linear_eq (i : I) (p : MvPolynomial I S) :
    linear i p = coeff (Finsupp.single i 1) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linear,coeff_C,eq_comm]
  | add p q hp hq =>
    simp only [linear,map_add,coeff_add] at *
    rw [hp,hq]
  | mul_X p j hp =>
    rw [linear,pderiv_mul,map_add,map_mul,constantCoeff_X,mul_zero,zero_add,
      map_mul,pderiv_X,Pi.single_apply,coeff_mul_X']
    by_cases h : j = i
    · subst j
      simp [constantCoeff_eq]
    simp [h]

def component (L : S →+ R) (p : MvPolynomial I S) : MvPolynomial I R :=
  Finsupp.mapRange L L.map_zero p

omit [Fintype I] [DecidableEq I] in
theorem coeff_component (L : S →+ R) (p : MvPolynomial I S) (m) :
    coeff m (component L p) = L (coeff m p) := rfl

omit [Fintype I] in
theorem linear_component (a : R →+* F) (L : S →+ R) (p : MvPolynomial I S) (i : I) :
    origin a (pderiv i (component L p)) = a (L (linear i p)) := by
  rw [origin,eval₂Hom_zero,RingHom.comp_apply,← linear,linear_eq,coeff_component,← linear_eq]

omit [DecidableEq I] in
theorem reconstruct (p : MvPolynomial I S) (c : R →+* S) (L : I → S →+ R) (b : I → S)
    (he : ∀ m, ∑ i, c (L i (coeff m p)) * b i = coeff m p) :
    ∑ i, C (b i) * MvPolynomial.map c (component (L i) p) = p := by
  ext m
  rw [coeff_sum,← he m]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul,coeff_map,coeff_component,mul_comm]

end
end ConjectureE.Implicit
