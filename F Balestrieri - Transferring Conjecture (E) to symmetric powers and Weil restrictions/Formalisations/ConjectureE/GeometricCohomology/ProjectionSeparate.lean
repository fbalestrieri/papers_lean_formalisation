import ConjectureE.GeometricCohomology.ProjectionVertical
import ConjectureE.GeometricCohomology.ProjectionShear

/-! # A separating coordinate without losing finiteness -/

namespace ConjectureE.GeometricCohomology.FiniteProjection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

theorem aeval_congr {I : Ideal A} {x y : A} (h : x - y ∈ I) (P : k[X]) :
    aeval x P ∈ I ↔ aeval y P ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.Quotient.mkₐ_eq_mk k I, ← aeval_algHom_apply, ← aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq.mpr h]

variable [CharZero k] [Algebra.FiniteType k A]

theorem finite_separating (m : Ideal A) [m.IsMaximal] (s : Set (Ideal A))
    (hf : s.Finite) (hm : ∀ M ∈ s, M.IsMaximal)
    (x a : A) (v : Fin n → A) (h : (evals (Fin.cons x v)).toRingHom.Finite) :
    ∃ (g : A) (P : k[X]), (evals (Fin.cons g v)).toRingHom.Finite ∧
      Stationary k m (g - a) ∧ Function.Surjective (aeval (R := k) (Ideal.Quotient.mk m g)) ∧
      aeval g P ∈ m ∧ ∀ M ∈ s, aeval g P ∈ M → M = m := by
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  haveI : Nontrivial A := Ideal.Quotient.mk_surjective (I := m) |>.nontrivial
  obtain ⟨g, P, ⟨Q, hQ, hjet⟩, hres, hp, hs⟩ := separating (k := k) m s hf hm a
  obtain ⟨z, hz, he⟩ := vertical_jets (insert m s) (hf.insert m)
    (by rintro M (rfl | hM); exact inferInstance; exact hm M hM) x g v h
  have hz' := he m (Set.mem_insert _ _)
  have hz₀ : z - g ∈ m := Ideal.pow_le_self (by decide : 2 ≠ 0) hz'
  refine ⟨z, P, hz, ⟨Q, hQ, (aeval_congr ?_ Q).mpr hjet⟩, ?_,
    (aeval_congr hz₀ P).mpr hp, ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using hz'
  · rw [Ideal.Quotient.eq.mpr hz₀]
    exact hres
  · intro M hM hP
    apply hs M hM
    have hh : z - g ∈ M := Ideal.pow_le_self (by decide : 2 ≠ 0)
      (he M (Set.mem_insert_of_mem _ hM))
    exact (aeval_congr hh P).mp hP

omit [CharZero k] in
theorem preliminary (m I : Ideal A) [m.IsMaximal] (v : Fin n → A)
    (hd : ringKrullDim A ≤ ↑(n+1)) (hI : ringKrullDim (A ⧸ I) ≤ n) :
    ∃ (x : A) (w : Fin n → A), (evals (Fin.cons x w)).toRingHom.Finite ∧
      ((Ideal.Quotient.mkₐ k I).comp (evals w)).toRingHom.Finite ∧
      ∀ i, w i - v i ∈ m ^ 2 := by
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  haveI : Nontrivial A := Ideal.Quotient.mk_surjective (I := m) |>.nontrivial
  obtain ⟨f, hf, hfin⟩ := finite_jets (AlgHom.id k A) Function.surjective_id
    (Ideal.Quotient.mkₐ k m) hd (Fin.cons 0 v)
  have hker : RingHom.ker ((Ideal.Quotient.mkₐ k m).comp (AlgHom.id k A)) = m :=
    Ideal.Quotient.mkₐ_ker k m
  rw [hker] at hf
  have hm : f 0 ∈ m := Ideal.pow_le_self (by decide : 2 ≠ 0)
    (by simpa using hf 0)
  obtain ⟨w, hw, h, hjet⟩ := simultaneous (Ideal.Quotient.mkₐ k I)
    (Ideal.Quotient.mkₐ_surjective k I) hI f hfin hm
  have e : Fin.cons (w 0) (w ∘ Fin.succ) = w := by
    funext i
    cases i using Fin.cases <;> simp
  refine ⟨w 0, w ∘ Fin.succ, by rw [e]; exact hw, h, fun i => ?_⟩
  simpa using (m ^ 2 : Ideal A).add_mem (hjet i) (hf i.succ)

end
end ConjectureE.GeometricCohomology.FiniteProjection
