import ConjectureE.ComparisonTheory.RegularOpen

/-! # Rational regular values in characteristic zero -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

open GeometricCohomology.Jet

theorem evaluated (x : Fin n → A) (c : Fin n → k) (m : Ideal A)
    (h : ∀ i, x i - algebraMap k A (c i) ∈ m) (P : Poly n) :
    evals x P - algebraMap k A (MvPolynomial.eval c P) ∈ m := by
  let f := Ideal.Quotient.mkₐ k m
  have e : f.comp (evals x) = (Algebra.ofId k (A ⧸ m)).comp (evals c) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact (Ideal.Quotient.eq.mpr (h i)).trans (f.commutes _)
  apply Ideal.Quotient.eq.mp
  exact (DFunLike.congr_fun e P).trans (f.commutes _).symm

theorem avoids (x : Fin n → A) (P : Poly n) (hP : P ≠ 0) [Infinite k] :
    ∃ c : Fin n → k, ∀ m : Ideal A, m ≠ ⊤ → (∀ i, x i - algebraMap k A (c i) ∈ m) →
      evals x P ∉ m := by
  obtain ⟨c,hc⟩ : ∃ c, MvPolynomial.eval c P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun c => by rw [h,map_zero])
  refine ⟨c,fun m hm h he => ?_⟩
  have hy := m.sub_mem he (evaluated x c m h P)
  rw [sub_sub_cancel] at hy
  exact hm (Ideal.eq_top_of_isUnit_mem m hy ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k A)))

theorem regular_value [Algebra.FiniteType k A] [CharZero k] [IsDomain A] (x : Fin n → A)
    (hd : ringKrullDim A = ↑n) {b : A} (hb : b ≠ 0) :
    ∃ c : Fin n → k, ∀ (m : Ideal A) [m.IsPrime], (∀ i, x i - algebraMap k A (c i) ∈ m) →
      b ∉ m ∧ ((algebraMap A (Localization.AtPrime m)).comp (evals x).toRingHom).FormallyEtale := by
  by_cases hx : AlgebraicIndependent k x
  · obtain ⟨a,ha,he⟩ := regular_open x hd hx
    obtain ⟨p,hp,r,hr⟩ := divisor_relation (k := k) x (by rw [Nat.card_fin,hd]) (mul_ne_zero ha hb)
    obtain ⟨c,hc⟩ := avoids x p hp
    refine ⟨c,fun m hm h => ?_⟩
    have H := hc m hm.ne_top h
    rw [hr] at H
    exact ⟨fun h => H (m.mul_mem_right _ (m.mul_mem_left _ h)),
      he m (fun h => H (m.mul_mem_right _ (m.mul_mem_right _ h)))⟩
  rw [algebraicIndependent_iff_injective_aeval,injective_iff_map_eq_zero] at hx
  push Not at hx
  obtain ⟨p,hp,hne⟩ := hx
  obtain ⟨c,hc⟩ := avoids x p hne
  exact ⟨c,fun m hm h => (hc m hm.ne_top h (hp.symm ▸ m.zero_mem)).elim⟩

end
end ConjectureE.ComparisonTheory.Projection
