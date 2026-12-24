import ConjectureE.SheafLift.FieldRestriction

/-! # Galois torsors between two field tests -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left
variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]

theorem separable_etale (k K : Type) [Field k] [CharZero k] [Field K]
    [Algebra k K] [FiniteDimensional k K] : Algebra.Etale k K :=
  { formallyEtale := Algebra.FormallyEtale.of_isSeparable k K
    finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }

attribute [local instance] separable_etale

variable [Algebra k K] [FiniteDimensional k K] [Algebra k E] [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower k K E]

abbrev downTo (k K E : Type) [Field k] [CharZero k] [Field K] [Field E]
    [Algebra k K] [FiniteDimensional k K] [Algebra k E] [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower k K E] := arrow (incl k K E)

abbrev act (k : Type) [Field k] [CharZero k] [Algebra k K] [Algebra k E]
    [IsScalarTower k K E] [FiniteDimensional k E] (g : Gal(E/K)) :=
  arrow (g.toAlgHom.restrictScalars k)

theorem galois_torsor (k K E : Type) [Field k] [CharZero k] [Field K] [Field E]
    [Algebra k K] [FiniteDimensional k K] [Algebra k E] [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower k K E] [IsGalois K E] :
    Torsor (downTo k K E) (act k (K := K)) := by
  haveI : Subsingleton (test k K).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  haveI : Surjective (downTo k K E).left :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint E,Subsingleton.elim _ _⟩⟩
  apply torsor_of_action (𝟙 (space k)) _ (fun g : Gal(E/K) => g.toAlgHom.restrictScalars k)
    rfl (fun _ _ => rfl)
  · intro g
    rw [downTo,arrow_comp]
    exact congrArg arrow (AlgHom.ext fun x => g.commutes x)
  · intro g h e
    exact AlgEquiv.ext fun a => DFunLike.congr_fun e a
  intro D _ _ _ _ a b e
  rw [downTo,arrow_comp,arrow_comp] at e
  letI : Algebra K D := (a.comp (incl k K E)).toAlgebra
  let u : E →ₐ[K] D := { __ := a.toRingHom, commutes' := fun _ => rfl }
  let v : E →ₐ[K] D := { __ := b.toRingHom, commutes' := fun x => DFunLike.congr_fun (arrow_injective e).symm x }
  let f := IsScalarTower.toAlgHom K D (FractionRing D)
  obtain ⟨g,hg⟩ := normal_embeddings (f.comp u) (f.comp v)
  exact ⟨g,AlgHom.ext fun x => IsFractionRing.injective D (FractionRing D) (hg x)⟩

theorem finite_lift {A B : Ab (space k)} (φ : A ⟶ B) [Epi φ] (x : Sec B (test k K)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E)
      (_ : Algebra K E) (_ : IsScalarTower k K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (y : Sec A (test k E)),
        atTest φ _ y = res _ (downTo k K E) x := by
  obtain ⟨D,_,_,_,_,_,_,y,hy⟩ := affine_lift φ x
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨E,⟨b⟩⟩ := finite_point K (AlgebraicClosure K) (R := K) (B := D)
  haveI fin : FiniteDimensional k E := Module.Finite.trans K _
  refine ⟨E,inferInstance,inferInstance,fin,inferInstance,inferInstance,
    inferInstance,inferInstance,res A (arrow (b.restrictScalars k)) y,?_⟩
  rw [natural,hy,res_comp,arrow_comp]
  have e : (b.restrictScalars k).comp (incl k K D) = incl k K E :=
    AlgHom.ext fun x => b.commutes x
  rw [e]

end
end ConjectureE.SheafLift.Third
