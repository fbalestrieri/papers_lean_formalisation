import ConjectureE.BrauerGeometry.QuotientProjectivity

/-! # The norm morphism to the symmetric quotient -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open ZeroCycle SheafLift Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L K F M : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Field K]
    [Field F] [Field M] [Algebra L K] [Module.Finite L K] [Algebra L F]
    {m : ℕ} {X Y S T : Scheme.{0}}

/-- A finite splitting field with all embeddings explicitly enumerated. -/
theorem finite_split (hm : Module.finrank L K = m) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra L B) (_ : Module.Finite L B),
      Nonempty (Fin m ≃ (K →ₐ[L] B)) := by
  let Ω := AlgebraicClosure L
  let B := IntermediateField.normalClosure L K Ω
  haveI : Nonempty (K →ₐ[L] Ω) := ⟨IsAlgClosed.lift⟩
  haveI : IsNormalClosure L K B := inferInstance
  exact ⟨B,inferInstance,inferInstance,inferInstance,
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card_of_splits L K B
      IsNormalClosure.splits,hm])⟩⟩

omit [CharZero L] [Module.Finite L K] in
theorem post_injective [Algebra L M] (a : F →ₐ[L] M) :
    Function.Injective (fun t : K →ₐ[L] F => a.comp t) := by
  intro t u e
  exact AlgHom.ext fun x => a.injective (DFunLike.congr_fun e x)

/-- A list of all embeddings over a splitting field stays complete in
every larger field. -/
theorem post_bijective [Algebra L M] (hm : Module.finrank L K = m)
    (e : Fin m ≃ (K →ₐ[L] F)) (a : F →ₐ[L] M) :
    Function.Bijective (fun t => a.comp (e t)) := by
  let Ω := AlgebraicClosure M
  let b := IsScalarTower.toAlgHom L M Ω
  have hinj : Function.Injective (fun t => a.comp (e t)) := (post_injective a).comp e.injective
  have hb : Function.Injective (fun t : K →ₐ[L] M => b.comp t) := post_injective b
  have hc : Fintype.card (K →ₐ[L] M) = Fintype.card (Fin m) := by
    refine le_antisymm ?_ (Fintype.card_le_of_injective _ hinj)
    refine (Fintype.card_le_of_injective _ hb).trans ?_
    rw [AlgHom.card,Fintype.card_fin,hm]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hc.symm⟩

omit [CharZero L] [Module.Finite L K] in
theorem arrows {B : Type} [Field B] [Algebra L B] (a : F →ₐ[L] B) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ toBase L F = toBase L B := by
  rw [toBase,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext a.comp_algebraMap)

omit [CharZero L] [Module.Finite L K] in
theorem as_algHom [Algebra L M] (f : space M ⟶ space F) (hf : f ≫ toBase L F = toBase L M) :
    ∃ a : F →ₐ[L] M, f = Spec.map (CommRingCat.ofHom a.toRingHom) := by
  have he : (Spec.preimage f).hom.comp (algebraMap L F) = algebraMap L M := by
    unfold toBase at hf
    rw [← Spec.map_preimage f,← Spec.map_comp] at hf
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hf)
  exact ⟨⟨(Spec.preimage f).hom,DFunLike.congr_fun he⟩,(Spec.map_preimage f).symm⟩

theorem etale [Module.Finite L F] : Etale (toBase L F) := by
  haveI : Algebra.Etale L F :=
    ⟨Algebra.FormallyEtale.of_isSeparable L F,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact etale_spec L F

end
end ConjectureE.Transfer.SymmetricMap
