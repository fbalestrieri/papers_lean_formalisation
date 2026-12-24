import ConjectureE.SheafLift.FixedFinite
import ConjectureE.SheafLift.InvariantTransport
import ConjectureE.Adelic.ArithmeticReciprocity
import ConjectureE.SheafLift.InvariantCorrection

/-! # The global norm obstruction is a generator difference -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance high] FinitePlaces.nontriviallyNormed
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

open NumberField IsDedekindDomain FieldCohomology
open FinitePlaces renaming Completion → CompAt

open FinitePlaces

variable {k : Type} [Field k] [CharZero k] [Algebra k K] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] [FiniteDimensional k E] [Fintype Gal(E/K)]
attribute [local instance] separable_etale

open Adelic Adelic.Arithmetic

variable [IsGalois K E] [Fact (Nat.card Gal(E/K)).Prime]

theorem allowed (x : Brauer (space E)) : Permitted (fun w => valueAt w x) := by
  constructor
  · intro w hw
    cases w with
    | finite | complex => exact False.elim hw
    | real v h => exact real_at v h x
  intro w hf hr
  cases w with
  | finite => exact False.elim (hf trivial)
  | real => exact False.elim (hr trivial)
  | complex v h => exact complex_at v h x

omit [NumberField K] [IsGalois K E] [Fact (Nat.card Gal(E/K)).Prime] [Fintype Gal(E/K)] in
theorem value_act (g : Gal(E/K)) (w : Place E) (x : Classes k E) :
    valueAt w (br k E (res _ (act k g) x)) = valueAt (move g w) (br k E x) := by
  rw [act,br_res]
  exact value_move g w _

omit [NumberField K] [IsGalois K E] [Fact (Nat.card Gal(E/K)).Prime] in
theorem value_norm {d : Classes k E}
    (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0) (w : Place E) :
    ∑ a : Gal(E/K), valueAt (move a w) (br k E d) = 0 := by
  have H := congrArg (fun x => valueAt w (br k E x)) hd
  simpa only [orbit_apply,map_sum,map_zero,value_act] using H

theorem fixed_value (g : Gal(E/K)) (hg : g ≠ 1)
    {d : Classes k E} (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0)
    (w : Place E) (h : move g w = w) : valueAt w (br k E d) = 0 := by
  cases w with
  | finite v =>
    have hv (a : Gal(E/K)) : FinitePlaces.shift a v = v :=
      Place.finite.inj (fixed_of_prime (.finite v) hg h a)
    rw [finite_at,fixed_finite v hv hd,map_zero]
  | real v hv => exact (hg (real_free g v hv h)).elim
  | complex v hv => exact complex_at v hv _

theorem field_difference (g : Gal(E/K)) (hg : g ≠ 1)
    (d : Classes k E) (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0) :
    ∃ c, Lifts (gm k) (d - (res _ (act k g) c - c)) := by
  have gen : ∀ a, a ∈ Subgroup.zpowers g := fun _ => mem_zpowers_of_prime_card rfl hg
  let seq := Adelic.Arithmetic.field_sequence (𝟙 (space E))
  obtain ⟨r,hr,⟨real,complex⟩,tot,diff⟩ := difference_sum_zero g gen
    (fun w => valueAt w (br k E d)) (seq.support _) (allowed _) (fixed_value g hg hd)
    (value_norm hd)
  obtain ⟨z,hz⟩ := seq.exact r hr real complex tot
  obtain ⟨c,rfl⟩ := br_surj (k := k) z
  refine ⟨c,(br_zero _).mp ?_⟩
  apply seq.injective
  intro w
  change valueAt w _ = 0
  rw [map_sub,map_sub,map_sub,map_sub,value_act]
  exact sub_eq_zero.mpr ((diff w).symm.trans (congrArg₂ (· - ·)
    (hz (move g w)).symm (hz w).symm))

end
end ConjectureE.SheafLift.Third
