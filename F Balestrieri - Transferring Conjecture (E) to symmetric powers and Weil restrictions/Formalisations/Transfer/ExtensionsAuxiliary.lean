import Transfer.ExtensionsEisenstein
import Transfer.ExtensionsApproximation
import ConjectureE.PrimeDensity.CyclicNormClasses
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import ConjectureE.FinitePlaces.CompletionRestriction

/-! # Forcing irreducibility over a chosen finite extension

Take an unramified rational prime outside the prescribed places, and use
its image in the base as a common uniformizer in the normal closure.
-/

open NumberField IsDedekindDomain Filter WithZero Polynomial
open scoped ConjectureE.LocalApproximation
namespace ConjectureE.Transfer
open PrimeDensity FinitePlaces LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G] [Algebra F G]

private theorem below_lt (P : HeightOneSpectrum (𝓞 G)) (x y : F) :
    (below F (FinitePlace.mk P)).val x < (below F (FinitePlace.mk P)).val y ↔
    P.valuation G (algebraMap F G x) < P.valuation G (algebraMap F G y) := by
  let w := FinitePlace.mk P
  have H : (below F w).val.IsEquiv (place (algebraMap F (FinitePlaces.Completion w))) := below_over w
  rw [H.lt_iff_lt]
  change ‖algebraMap F (FinitePlaces.Completion w) x‖ < ‖algebraMap F (FinitePlaces.Completion w) y‖ ↔ _
  rw [IsScalarTower.algebraMap_apply F G (FinitePlaces.Completion w),
    IsScalarTower.algebraMap_apply F G (FinitePlaces.Completion w),
    FinitePlaces.norm_map,FinitePlaces.norm_map]
  change FinitePlace.mk P (algebraMap F G x) < FinitePlace.mk P (algebraMap F G y) ↔ _
  rw [FinitePlace.mk_apply,FinitePlace.mk_apply,FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P)).lt_iff_lt

private theorem eventually_unit (u : FinitePlace F) :
    ∀ᶠ p : Nat.Primes in cofinite, u.val (p.val : F) = 1 := by
  obtain ⟨⟨q,Q⟩,he⟩ := (forget_bijective F).2 ⟨u.maximalIdeal.asIdeal,inferInstance⟩
  have eq : Q.val = u.maximalIdeal.asIdeal := congrArg Subtype.val he
  have hq : u.maximalIdeal.asIdeal ∈ overPrimes F q := eq ▸ Q.property
  refine (eventually_cofinite_ne q).mono fun p hp => ?_
  have h := valuation_at_other q p hp u.maximalIdeal hq
  change u (p.val : F) = 1
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal u]
  rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',h,map_one,NNReal.coe_one]

private theorem auxiliary_prime [IsGalois ℚ G] (S : Set (Place F)) (hS : S.Finite) :
    ∃ (P : HeightOneSpectrum (𝓞 G)) (p : Nat.Primes),
      Place.finite (below F (FinitePlace.mk P)) ∉ S ∧ P.valuation G (p.val : G) = exp (-1) := by
  let T := Place.finite ⁻¹' S
  have hT : T.Finite :=
    hS.preimage (show Function.Injective (Place.finite (K := F)) from fun _ _ => Place.finite.inj).injOn
  haveI := hT.to_subtype
  have h : ∀ᶠ p : Nat.Primes in cofinite, ∀ v : T, v.val.val (p.val : F) = 1 :=
    eventually_all.mpr fun v => eventually_unit _
  obtain ⟨p,hsep,hp⟩ := ((separated G).and h).exists
  obtain ⟨Q,hmax,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 G) (primeBase p)
  let P : HeightOneSpectrum (𝓞 G) := ⟨Q,hmax.isPrime,prime_ne_zero (K:=G) ⟨Q,hmax⟩⟩
  have hP := valuation_at_prime p hsep P ((mem_over G p Q).mpr ⟨hmax.isPrime,ho⟩)
  refine ⟨P,p,fun hi => ?_,hP⟩
  have ht := (below_lt P (p.val : F) 1).mpr (by
    rw [map_natCast,map_one,hP,map_one,← exp_zero,exp_lt_exp]; decide)
  rw [map_one] at ht
  exact ht.ne (hp ⟨_,hi⟩)

variable {d : ℕ}

private theorem isOpen_center (v : Place F) (t : v.FieldAt) :
    IsOpen (⋂ i, {a : Fin d → v.FieldAt | ‖a i - t‖ < ‖t‖}) :=
  isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const

private theorem auxiliary_open_galois [IsGalois ℚ G] (S : Set (Place F)) (hS : S.Finite)
    (hd : 0 < d) :
    ∃ (v : Place F) (U : Set (Fin d → v.FieldAt)), v ∉ S ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ a : Fin d → F, (fun i => algebraMap F v.FieldAt (a i)) ∈ U →
        Irreducible ((monicForm a).map (algebraMap F G)) := by
  obtain ⟨P,p,hv,hP⟩ := auxiliary_prime (G := G) S hS
  let v : Place F := .finite (below F (FinitePlace.mk P))
  let t := algebraMap F v.FieldAt (p.val : F)
  let U : Set (Fin d → v.FieldAt) := ⋂ i, {a | ‖a i - t‖ < ‖t‖}
  refine ⟨v,U,hv,?_,?_,?_⟩
  · exact isOpen_center v t
  · refine ⟨fun _ => t,Set.mem_iInter.mpr fun i => ?_⟩
    change ‖t - t‖ < ‖t‖
    rw [sub_self,norm_zero,norm_pos_iff]
    exact (map_ne_zero_iff _ (algebraMap F v.FieldAt).injective).mpr
      (Nat.cast_ne_zero.mpr p.property.ne_zero)
  intro a ha
  rw [form_map]
  apply irreducible_of_uniformizer_coefficients (P.valuation G) hd
  intro i
  have hi : ‖algebraMap F v.FieldAt (a i) - algebraMap F v.FieldAt (p.val : F)‖ <
      ‖algebraMap F v.FieldAt (p.val : F)‖ := Set.mem_iInter.mp ha i
  rw [← map_sub,norm_at,norm_at] at hi
  have h := (below_lt P (a i - (p.val : F)) (p.val : F)).mp hi
  rw [map_sub,map_natCast] at h
  exact ((P.valuation G).map_eq_of_sub_lt h).trans hP

/-- At one extra place we can impose a nonempty open condition forcing
irreducibility after scalar extension to an arbitrary number field. -/
theorem auxiliary_open (M : Type) [Field M] [NumberField M] [Algebra F M]
    (S : Set (Place F)) (hS : S.Finite) (hd : 0 < d) :
    ∃ (v : Place F) (U : Set (Fin d → v.FieldAt)), v ∉ S ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ a : Fin d → F, (fun i => algebraMap F v.FieldAt (a i)) ∈ U →
        Irreducible ((monicForm a).map (algebraMap F M)) := by
  let L := IntermediateField.normalClosure ℚ M (AlgebraicClosure M)
  haveI : NumberField L := NumberField.of_module_finite ℚ L
  letI : Algebra F L := Algebra.compHom L (algebraMap F M)
  haveI : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v,U,hv,hop,hne,h⟩ := auxiliary_open_galois (G := L) S hS hd
  refine ⟨v,U,hv,hop,hne,fun a ha => ?_⟩
  apply Monic.irreducible_of_irreducible_map (algebraMap M L) _ ((form_monic a).map _)
  rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq]
  exact h a ha

end
end ConjectureE.Transfer
