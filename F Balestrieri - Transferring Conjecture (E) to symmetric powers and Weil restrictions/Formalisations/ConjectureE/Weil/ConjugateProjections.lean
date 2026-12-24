import ConjectureE.Weil.GeometricProjections
import ConjectureE.Adic.AdicBaseChange

/-! # Galois conjugacy of projections to the geometric factors -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 320000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

variable (b : K →ₐ[k] Ω) (g : Gal(Ω/k)) (h : g.toAlgHom.comp a = b)

theorem transitive_embeddings [Normal k Ω] :
    ∃ σ : Gal(Ω/k), σ.toAlgHom.comp a = b := by
  letI : Algebra K Ω := a.toRingHom.toAlgebra
  haveI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  exact ⟨AlgEquiv.ofBijective (b.liftNormal Ω) (AlgHom.normal_bijective k Ω Ω _),
    AlgHom.ext fun x => b.liftNormal_commutes Ω x⟩

include h in
@[reassoc] theorem fieldMap_conjugate :
    fieldMap g.toAlgHom ≫ fieldMap a = fieldMap b := by
  subst b
  unfold fieldMap
  rw [← Spec.map_comp]
  rfl

def conjugateArrow : factorSpace p b ⟶ factorSpace p a :=
  pullback.lift (forgetFactor p b) (factorStructure p b ≫ fieldMap g.toAlgHom)
    (by rw [Category.assoc,fieldMap_conjugate a b g h]; exact pullback.condition)

@[reassoc] theorem conjugateArrow_fst :
    conjugateArrow p a b g h ≫ forgetFactor p a = forgetFactor p b := pullback.lift_fst ..

@[reassoc] theorem conjugateArrow_snd :
    conjugateArrow p a b g h ≫ factorStructure p a = factorStructure p b ≫ fieldMap g.toAlgHom :=
  pullback.lift_snd ..

include h in
theorem pointAt_conjugate : scalarAutomorphism s g ≫ pointAt s a = pointAt s b := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K s = pointAt s b ≫ extensionProjection K s
    rw [Category.assoc,pointAt_projection,scalarAutomorphism_projection,pointAt_projection]
  · change (_ ≫ _) ≫ extensionStructure K s = pointAt s b ≫ extensionStructure K s
    rw [Category.assoc,pointAt_structure,← Category.assoc,Adic.scalar_structure,pointAt_structure]
    change (extensionStructure Ω s ≫ fieldMap g.toAlgHom) ≫ fieldMap a = _
    rw [Category.assoc,fieldMap_conjugate a b g h]

theorem projection_conjugate :
    scalarAutomorphism s g ≫ geometricProjection s p f hf a =
      geometricProjection s p f hf b ≫ conjugateArrow p a b g h := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ forgetFactor p a = (_ ≫ _) ≫ forgetFactor p a
    rw [Category.assoc,geometricProjection_fst,← Category.assoc,pointAt_conjugate s a b g h,
      Category.assoc,conjugateArrow_fst,geometricProjection_fst]
  · change (_ ≫ _) ≫ factorStructure p a = (_ ≫ _) ≫ factorStructure p a
    rw [Category.assoc,geometricProjection_snd,Adic.scalar_structure,
      Category.assoc,conjugateArrow_snd,geometricProjection_snd_assoc]
    rfl

end
end ConjectureE.Weil
