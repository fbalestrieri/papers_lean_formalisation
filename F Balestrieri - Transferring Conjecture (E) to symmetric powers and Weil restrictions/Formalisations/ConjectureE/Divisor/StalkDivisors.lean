import ConjectureE.SpreadCover.ConstantCovers

/-! # Height-one points in the spectrum of a stalk -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

variable {x y : X}

def CodimOne [IsIntegral X] (x : X) : Prop :=
  x ≠ genericPoint X ∧ ∀ z, z ⤳ x → z = genericPoint X ∨ z = x

def center (x : X) (P : PrimeSpectrum (X.presheaf.stalk x)) : X := X.fromSpecStalk x P

theorem center_spec (P : PrimeSpectrum (X.presheaf.stalk x)) : center x P ⤳ x := by
  change center x P ∈ {y : X | y ⤳ x}
  rw [← Scheme.range_fromSpecStalk]
  exact ⟨P,rfl⟩

theorem center_le (P Q : PrimeSpectrum (X.presheaf.stalk x)) :
    center x P ⤳ center x Q ↔ P ≤ Q :=
  (Scheme.Hom.isEmbedding (X.fromSpecStalk x)).isInducing.specializes_iff.trans
    (PrimeSpectrum.le_iff_specializes _ _).symm

def place (h : y ⤳ x) : PrimeSpectrum (X.presheaf.stalk x) :=
  Spec.map (X.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint _)

theorem center_place (h : y ⤳ x) : center x (place h) = y := by
  change (Spec.map (X.presheaf.stalkSpecializes h) ≫ X.fromSpecStalk x) _ = _
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.fromSpecStalk_closedPoint]

theorem place_center (P : PrimeSpectrum (X.presheaf.stalk x)) : place (center_spec P) = P :=
  (Scheme.Hom.isEmbedding (X.fromSpecStalk x)).injective (center_place _)

theorem center_generic [IsIntegral X] (P : PrimeSpectrum (X.presheaf.stalk x)) :
    center x P = genericPoint X ↔ P.asIdeal = ⊥ := by
  let Q : PrimeSpectrum (X.presheaf.stalk x) := ⟨⊥,inferInstance⟩
  have H : center x Q = genericPoint X := by
    let h : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
    have e : center x Q ⤳ center x (place h) := (center_le _ _).mpr
      (show Q.asIdeal ≤ (place h).asIdeal from bot_le)
    rw [center_place] at e
    exact (e.antisymm ((genericPoint_spec X).specializes trivial)).eq
  rw [← H]
  exact ⟨fun h => congrArg PrimeSpectrum.asIdeal
    ((Scheme.Hom.isEmbedding (X.fromSpecStalk x)).injective h),
    fun e => congrArg (center x) (PrimeSpectrum.ext e)⟩

def primePoint {a : X.presheaf.stalk x} (ha : Prime a) : X :=
  center x ⟨Ideal.span {a},(Ideal.span_singleton_prime ha.ne_zero).mpr ha⟩

theorem prime_spec {a : X.presheaf.stalk x} (ha : Prime a) : primePoint ha ⤳ x :=
  center_spec _

theorem prime_nonunit {a : X.presheaf.stalk x} (ha : Prime a)
    (b : X.presheaf.stalk x) :
    ¬ IsUnit (X.presheaf.stalkSpecializes (prime_spec ha) b) ↔ a ∣ b := by
  change b ∈ (place (prime_spec ha)).asIdeal ↔ _
  rw [show place (prime_spec ha) = ⟨Ideal.span {a},(Ideal.span_singleton_prime ha.ne_zero).mpr ha⟩ from place_center _]
  exact Ideal.mem_span_singleton

theorem prime_codim [IsIntegral X] [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {a : X.presheaf.stalk x} (ha : Prime a) : CodimOne (primePoint ha) := by
  let P : PrimeSpectrum (X.presheaf.stalk x) :=
    ⟨Ideal.span {a},(Ideal.span_singleton_prime ha.ne_zero).mpr ha⟩
  refine ⟨fun e => ha.ne_zero (Ideal.span_singleton_eq_bot.mp ((center_generic P).mp e)),?_⟩
  intro z hz
  let Q := place (hz.trans (prime_spec ha))
  have e : center x Q = z := center_place _
  have le : Q.asIdeal ≤ P.asIdeal := (center_le Q P).mp (e.symm ▸ hz)
  rw [← e,center_generic]
  by_cases h : Q.asIdeal = ⊥
  · exact Or.inl h
  obtain ⟨u,hu,hu'⟩ := Q.isPrime.exists_mem_prime_of_ne_bot h
  have hd : a ∣ u := Ideal.mem_span_singleton.mp (le hu)
  have he : u ∣ a := ((ha.dvd_prime_iff_associated hu').mp hd).symm.dvd
  exact Or.inr (congrArg (center x) (show Q = P from PrimeSpectrum.ext
    (le.antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_of_dvd _ he hu))))))

end
end ConjectureE.Divisor
