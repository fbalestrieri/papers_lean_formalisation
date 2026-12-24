import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! # Generators of an ideal in an unramified local algebra -/

open IsLocalRing
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {R S L E : Type} [CommRing R] [CommRing S] [CommRing L] [CommRing E]

/-- If the closed subscheme comes by a quotient of the base, its
ideal in an unramified neighbourhood comes from the same quotient.
Compare two lifts to the first infinitesimal neighbourhood. -/
theorem ideal_generated (R : Type) [CommRing R] [Algebra R L]
    [Algebra.FormallyUnramified R L] [IsLocalRing L] [IsNoetherianRing L]
    (P : Ideal L) (hp : P ≠ ⊤) (hs : Function.Surjective (algebraMap R (L ⧸ P))) :
    P = (P.under R).map (algebraMap R L) := by
  let J := (P.under R).map (algebraMap R L)
  let K := J ⊔ P ^ 2
  have hk : K ≤ P := sup_le Ideal.map_comap_le (Ideal.pow_le_self (by decide))
  let a := Algebra.ofId R (L ⧸ P)
  let b := Algebra.ofId R (L ⧸ K)
  have he : RingHom.ker a.toRingHom ≤ RingHom.ker b.toRingHom := by
    intro x h
    change Ideal.Quotient.mk P (algebraMap R L x) = 0 at h
    change Ideal.Quotient.mk K (algebraMap R L x) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show J ≤ K from le_sup_left)
    exact Ideal.mem_map_of_mem (algebraMap R L) (I := P.under R)
      (Ideal.Quotient.eq_zero_iff_mem (I := P) |>.mp h)
  let t := a.liftOfSurjective hs b he
  let u := Ideal.Quotient.mkₐ R K
  let v := t.comp (Ideal.Quotient.mkₐ R P)
  have hn : IsNilpotent (RingHom.ker (Ideal.Quotient.factor hk)) := by
    refine ⟨2,?_⟩
    change RingHom.ker (Ideal.Quotient.factor hk) ^ 2 = ⊥
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,
      Ideal.mk_ker]
    exact le_sup_right
  have heq : u = v := by
    apply Algebra.FormallyUnramified.ext' (Ideal.Quotient.factor hk) hn
    intro x
    change Ideal.Quotient.mk P x = Ideal.Quotient.factor hk (t (Ideal.Quotient.mk P x))
    obtain ⟨r,hr⟩ := hs (Ideal.Quotient.mk P x)
    rw [← hr]
    exact congrArg (Ideal.Quotient.factor hk) (t.commutes r).symm
  refine le_antisymm ?_ Ideal.map_comap_le
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (Ideal.fg_of_isNoetherianRing P)
    ((le_maximalIdeal hp).trans (maximalIdeal_le_jacobson _))
  intro x hx
  have hz : u x = 0 := by
    rw [heq]
    change t (Ideal.Quotient.mk P x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  have h : x ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp hz
  simpa only [K,sq] using h

theorem kernel_generated [Algebra R S] [Algebra R L] [IsLocalRing L] [IsNoetherianRing L]
    [Algebra.FormallyUnramified R L] [Nontrivial E] (T : Submonoid R) [IsLocalization T S]
    (s : S →+* L) (hs : ∀ r, s (algebraMap R S r) = algebraMap R L r)
    (a : L →+* E) (ha : Function.Surjective (a.comp s)) :
    RingHom.ker a = ((RingHom.ker a).under R).map (algebraMap R L) := by
  letI := s.toAlgebra
  haveI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r => (hs r).symm
  haveI := Algebra.FormallyUnramified.of_restrictScalars R S L
  let P := RingHom.ker a
  have h : Function.Surjective (algebraMap S (L ⧸ P)) := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,hz⟩ := ha (a y)
    refine ⟨z,Ideal.Quotient.eq.mpr ?_⟩
    change a (s z - y) = 0
    rw [map_sub,sub_eq_zero]
    exact hz
  have he := ideal_generated S P (RingHom.ker_ne_top a) h
  have e := IsLocalization.map_under T S (P.under S)
  rw [Ideal.under_under] at e
  rw [← e,Ideal.map_map,← IsScalarTower.algebraMap_eq] at he
  exact he

end
end ConjectureE.Projection
