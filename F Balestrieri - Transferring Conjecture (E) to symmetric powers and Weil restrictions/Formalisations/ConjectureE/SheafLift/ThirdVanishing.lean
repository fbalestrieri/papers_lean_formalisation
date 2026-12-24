import ConjectureE.SheafLift.PrimePowerDescent

/-! # Third étale cohomology of a number field with multiplicative coefficients -/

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

theorem galois_lift
    (z : Sec (nextObj (M k)) (test k K))
    (h : ∃ y, atTest (proj (M k)) (test k E) y = res _ (downTo k K E) z) :
    ∃ x, atTest (proj (M k)) (test k K) x = z := by
  apply sylow_lift (galois_torsor k K E)
  intro p hp S
  letI : Fact p.Prime := ⟨hp⟩
  let L := IntermediateField.fixedField S.toSubgroup
  haveI : FiniteDimensional k L := Module.Finite.trans K _
  haveI : IsScalarTower k L E := IsScalarTower.to₁₃₄ k K L E
  obtain ⟨n,hs⟩ := IsPGroup.iff_card.mp S.isPGroup'
  have he : Nat.card Gal(E/L) = p^n := by
    rw [IsGalois.card_aut_eq_finrank,IntermediateField.finrank_fixedField_eq_card,hs]
  obtain ⟨x,hx⟩ := power_lift n he (res _ (downTo k K L) z) (by rwa [res_comp,down_comp])
  refine ⟨res _ (downTo k L E) x,by rw [natural,hx,res_comp,down_comp],?_⟩
  intro a ha
  have eq : act k a ≫ downTo k L E = downTo k L E := by
    rw [act,downTo,arrow_comp]
    exact congrArg arrow (AlgHom.ext fun t =>
      (IntermediateField.mem_fixedField_iff S.toSubgroup t.val).mp t.property a ha)
  rw [res_comp,eq]

theorem number_field_test (z : Sec (nextObj (M k)) (test k K)) :
    ∃ x, atTest (proj (M k)) (test k K) x = z := by
  obtain ⟨F,_,_,_,_,_,_,_,y,hy⟩ := finite_lift (proj (M k)) z
  haveI : NumberField F := NumberField.of_module_finite k F
  exact galois_lift (E := F) z ⟨y,hy⟩

theorem number_field_lift (z : global (nextObj (M k))) :
    ∃ x : global (mid (M k)), atTest (proj (M k)) _ x = z := by
  obtain ⟨x,hx⟩ := number_field_test (res _ (overTop k k) z)
  refine ⟨res _ (fromTop k) x,?_⟩
  have he : fromTop k ≫ overTop k k = 𝟙 _ := (Brauer.terminalTest _).hom_ext _ _
  rw [natural,hx,res_comp,he,res_id]

end
end ConjectureE.SheafLift.Third
