import ConjectureE.SheafLift.BrauerDifference
import ConjectureE.SheafLift.CosetLifting

/-! # Descent in degree three through prime-power Galois extensions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k K E : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Field E] [NumberField E]

attribute [local instance] separable_etale
variable [Algebra k K] [FiniteDimensional k K] [Algebra k E] [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower k K E]

variable [IsGalois K E]

abbrev M (k : Type) [Field k] := two (gm k)

theorem prime_lift (hp : (Nat.card Gal(E/K)).Prime)
    (z : Sec (nextObj (M k)) (test k K))
    (h : ∃ y, atTest (proj (M k)) (test k E) y = res _ (downTo k K E) z) :
    ∃ x, atTest (proj (M k)) (test k K) x = z := by
  letI : Fact (Nat.card Gal(E/K)).Prime := ⟨hp⟩
  letI : IsCyclic Gal(E/K) := isCyclic_of_prime_card rfl
  haveI : Nontrivial Gal(E/K) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card]; exact hp.one_lt)
  obtain ⟨g,hg⟩ := exists_ne (1 : Gal(E/K))
  exact cyclic_lift_three (galois_torsor k K E) g
    (fun _ => mem_zpowers_of_prime_card rfl hg) (pid_lift k K) (field_difference g hg) z h

omit [NumberField K] [NumberField E] [IsGalois K E] in
theorem down_comp (L : IntermediateField K E) [FiniteDimensional k L] [IsScalarTower k L E] :
    downTo k L E ≫ downTo k K L = downTo k K E := by
  rw [downTo,downTo,downTo,arrow_comp]
  exact congrArg arrow (AlgHom.ext (fun x => (IsScalarTower.algebraMap_apply K L E x).symm))

theorem fixed_degree (H : Subgroup Gal(E/K)) :
    Module.finrank K (IntermediateField.fixedField H) = H.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  rw [H.index_mul_card,← IntermediateField.finrank_fixedField_eq_card H,
    Module.finrank_mul_finrank,IsGalois.card_aut_eq_finrank]

theorem power_lift {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (hG : Nat.card Gal(E/K) = p^n)
    (z : Sec (nextObj (M k)) (test k K))
    (h : ∃ y, atTest (proj (M k)) (test k E) y = res _ (downTo k K E) z) :
    ∃ x, atTest (proj (M k)) (test k K) x = z := by
  induction n generalizing K with
  | zero =>
    rw [pow_zero] at hG
    haveI : Subsingleton Gal(E/K) := (Nat.card_eq_one_iff_unique.mp hG).1
    have t := galois_torsor k K E
    haveI := t.surj
    obtain ⟨y,hy⟩ := h
    obtain ⟨x,hx⟩ := t.fixed y (fun a => by rw [Subsingleton.elim a 1,t.id,res_id])
    exact ⟨x,res_injective _ _ (by rw [← natural,hx,hy])⟩
  | succ n ih =>
    obtain ⟨H,hH,hi,hn⟩ := index_prime hG
    let L := IntermediateField.fixedField H
    haveI : FiniteDimensional k L := Module.Finite.trans K _
    haveI : IsScalarTower k L E := IsScalarTower.to₁₃₄ k K L E
    have hl : Nat.card Gal(E/L) = p^n := by
      rw [IsGalois.card_aut_eq_finrank,IntermediateField.finrank_fixedField_eq_card H,hH]
    have hprime : (Nat.card Gal(L/K)).Prime := by
      rw [IsGalois.card_aut_eq_finrank,fixed_degree H,hi]
      exact hp.out
    apply prime_lift hprime z
    apply ih hl
    rwa [res_comp,down_comp]

end
end ConjectureE.SheafLift.Third
