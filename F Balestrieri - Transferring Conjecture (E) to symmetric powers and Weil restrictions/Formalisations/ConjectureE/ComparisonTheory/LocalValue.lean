import ConjectureE.ComparisonTheory.RegularValue

/-! # Regularity of a parameter tuple evaluated in a local ring -/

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

open IsLocalRing
variable {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L]

omit [Algebra k A] [Algebra k L] in
theorem factor {f : A →+* L} (hf : f.FormallyEtale) {R : Type} [CommRing R] (g : R →+* A)
    (h : let m := (maximalIdeal L).comap f
         ((algebraMap A (Localization.AtPrime m)).comp g).FormallyEtale) :
    (f.comp g).FormallyEtale := by
  let m := (maximalIdeal L).comap f
  let B := Localization.AtPrime m
  have hu (x : m.primeCompl) : IsUnit (f x.val) := notMem_maximalIdeal.mp x.property
  let a : B →+* L := IsLocalization.lift hu
  have e : a.comp (algebraMap A B) = f := RingHom.ext (fun x => IsLocalization.lift_eq hu x)
  have he : (algebraMap A B).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization m.primeCompl)
  haveI : Algebra.FormallyEtale A B := RingHom.formallyEtale_algebraMap.mp he
  have ha : a.FormallyEtale := RingHom.FormallyEtale.of_comp
    (f := algebraMap A B) (RingHom.formallyUnramified_algebraMap.mpr inferInstance) (by rw [e];exact hf)
  rw [← e,RingHom.comp_assoc]
  exact h.comp ha

theorem local_value [Algebra.FiniteType k A] [CharZero k] [IsDomain A] (x : Fin n → A)
    (hd : ringKrullDim A = ↑n) {b : A} (hb : b ≠ 0) :
    ∃ c : Fin n → k, ∀ {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L]
      (f : A →ₐ[k] L), f.toRingHom.FormallyEtale →
      (∀ i, f (x i) - algebraMap k L (c i) ∈ maximalIdeal L) →
      IsUnit (f b) ∧ (evals (f ∘ x)).toRingHom.FormallyEtale := by
  obtain ⟨c,hc⟩ := regular_value (k := k) x hd hb
  refine ⟨c,fun {L} _ _ _ f hf h => ?_⟩
  let m := (maximalIdeal L).comap f.toRingHom
  have he (i : Fin n) : x i - algebraMap k A (c i) ∈ m := by
    change f (x i - algebraMap k A (c i)) ∈ maximalIdeal L
    rw [map_sub,f.commutes]
    exact h i
  obtain ⟨hu,het⟩ := hc m he
  refine ⟨notMem_maximalIdeal.mp hu,?_⟩
  have H := factor hf (evals x).toRingHom het
  change (f.comp (evals x)).toRingHom.FormallyEtale at H
  rw [MvPolynomial.comp_aeval] at H
  exact H

end
end ConjectureE.ComparisonTheory.Projection
