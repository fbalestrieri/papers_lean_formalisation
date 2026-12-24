import ConjectureE.LocalApproximation.SimpleRoots

/-! # Monic equations with coefficients in a prescribed frame -/

open Polynomial Filter Topology
namespace ConjectureE.LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {d : ℕ} {R : Type} [CommRing R] [Nontrivial R]

/-- The prescribed coefficients in increasing order of the power of X. -/
def monicForm (a : Fin d → R) : R[X] :=
  ((monicEquivDegreeLT (R := R) d).symm ((degreeLTEquiv R d).symm a)).val

theorem form_monic (a : Fin d → R) : (monicForm a).Monic :=
  ((monicEquivDegreeLT (R := R) d).symm ((degreeLTEquiv R d).symm a)).property.1

theorem form_degree (a : Fin d → R) : (monicForm a).natDegree = d :=
  ((monicEquivDegreeLT (R := R) d).symm ((degreeLTEquiv R d).symm a)).property.2

theorem form_low (a : Fin d → R) (i : ℕ) (h : i < d) :
    (monicForm a).coeff i = a ⟨i,h⟩ := by
  change (X^d + ((degreeLTEquiv R d).symm a).val).coeff i = _
  rw [coeff_add,coeff_X_pow,if_neg h.ne,zero_add]
  exact congrFun ((degreeLTEquiv R d).apply_symm_apply a) ⟨i,h⟩

omit [Nontrivial R] in
theorem monic_high {P : R[X]} (hm : P.Monic) (hd : P.natDegree = d) {i : ℕ} (hi : d ≤ i) :
    P.coeff i = if i = d then 1 else 0 := by
  subst d
  rcases hi.eq_or_lt with rfl | lt
  · rw [if_pos rfl,hm.coeff_natDegree]
  rw [if_neg lt.ne',coeff_eq_zero_of_natDegree_lt lt]

omit [Nontrivial R] in
theorem monic_ext {P Q : R[X]} (hp : P.Monic) (hq : Q.Monic)
    (dp : P.natDegree = d) (dq : Q.natDegree = d)
    (eq : ∀ i < d, P.coeff i = Q.coeff i) : P = Q := by
  ext i
  rcases lt_or_ge i d with lt | ge
  · exact eq i lt
  rw [monic_high hp dp ge,monic_high hq dq ge]

theorem form_map {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) (a : Fin d → R) :
    (monicForm a).map f = monicForm (f ∘ a) := by
  apply monic_ext ((form_monic a).map f) (form_monic _)
    (((form_monic a).natDegree_map f).trans (form_degree _)) (form_degree _)
  intro i hi
  rw [coeff_map,form_low _ _ hi,form_low _ _ hi]
  rfl

variable {E : Type} [NontriviallyNormedField E]

theorem form_continuous {T : Type*} [TopologicalSpace T] (f : T → Fin d → E)
    (h : ∀ i, Continuous fun t => f t i) (j : ℕ) :
    Continuous fun t => (monicForm (f t)).coeff j := by
  rcases lt_or_ge j d with lt | ge
  · simp only [form_low _ _ lt]
    exact h _
  simp only [monic_high (form_monic _) (form_degree _) ge]
  exact continuous_const

end
end ConjectureE.LocalApproximation
