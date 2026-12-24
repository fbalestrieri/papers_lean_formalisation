import ConjectureE.GeometricCohomology.Restriction.DerivationLift
import ConjectureE.GeometricCohomology.Restriction.GenericFactor

/-! # Generically vanishing relative differentials in characteristic zero -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open scoped KaehlerDifferential
open Polynomial
variable {S A : Type} [CommRing S] [CommRing A] [Algebra S A]

def unramifiedIdeal (S A : Type) [CommRing S] [CommRing A] [Algebra S A] : Ideal S :=
  Module.annihilator S Ω[A⁄S]

theorem simple_equation [IsDomain S] [CharZero S] [FaithfulSMul S A] {a : A}
    (h : IsAlgebraic S a) :
    ∃ P : S[X], aeval a P = 0 ∧ aeval a (derivative P) ≠ 0 := by
  classical
  have hn : ∃ n : ℕ, ∃ Q : S[X], Q.natDegree = n ∧ Q ≠ 0 ∧ aeval a Q = 0 := by
    obtain ⟨Q,hQ,hq⟩ := h
    exact ⟨_,Q,rfl,hQ,hq⟩
  obtain ⟨P,hP,hne,hp⟩ := Nat.find_spec hn
  have H : P.natDegree ≠ 0 := by
    intro he
    apply hne
    rw [eq_C_of_natDegree_eq_zero he] at hp ⊢
    rw [aeval_C] at hp
    rw [(FaithfulSMul.algebraMap_injective S A) (hp.trans (map_zero _).symm), map_zero]
  refine ⟨P,hp,fun he => ?_⟩
  exact Nat.find_min hn ((natDegree_derivative_lt H).trans_eq hP)
    ⟨_,rfl,fun h => H (natDegree_eq_zero_of_derivative_eq_zero h),he⟩

theorem differential_torsion [IsDomain S] [CharZero S] [FaithfulSMul S A]
    [IsDomain A] [Module.Finite S A] (x : Ω[A⁄S]) : ∃ r : S, r ≠ 0 ∧ r • x = 0 := by
  have H : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D S A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction H using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨P,hP,hp⟩ := simple_equation (Algebra.IsAlgebraic.isAlgebraic (R := S) a)
    obtain ⟨r,hr,c,hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := S) _).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hp)
    refine ⟨r,hr,?_⟩
    rw [← IsScalarTower.algebraMap_smul A,hc,mul_comm,mul_smul,
      ← Derivation.comp_aeval_eq,hP,map_zero,smul_zero]
  | zero => exact ⟨1,one_ne_zero,smul_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha,hy⟩ := hy
    obtain ⟨b,hb,hz⟩ := hz
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [smul_add,mul_smul,smul_comm a b,hy,mul_smul,hz,smul_zero,smul_zero,zero_add]
  | smul a y _ hy =>
    obtain ⟨r,hr,hy⟩ := hy
    exact ⟨r,hr,by rw [smul_comm,hy,smul_zero]⟩

theorem unramified_nonzero [IsDomain S] [CharZero S] [FaithfulSMul S A]
    [IsDomain A] [Module.Finite S A] : unramifiedIdeal S A ≠ ⊥ := by
  letI : Module.Finite S Ω[A⁄S] := Module.Finite.trans A _
  obtain ⟨r,hr,h⟩ := span_up_to_scalar (⊥ : Submodule S Ω[A⁄S]) differential_torsion
  have hm : r ∈ unramifiedIdeal S A := Module.mem_annihilator.mpr h
  intro he
  exact hr (Ideal.mem_bot.mp (he ▸ hm))

end
end ConjectureE.GeometricCohomology.Lefschetz
