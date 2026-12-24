import ConjectureE.Weil.TransportProjectionSum

/-! # The evaluation counit and the projections of the split Weil scheme -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

open ProjectiveWeil WeilEvaluation
attribute [local instance] MvPolynomial.gradedAlgebra
variable [CharZero k] [Module.Finite k K] [IsAlgClosed Ω]

def rhoArrow : factorSpace p a ⟶ pullback p (rho splitEmbeddings a) :=
  pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
    (by rw [Category.id_comp,Category.comp_id])
    (by rw [Category.id_comp,Category.comp_id,rho_eq])

instance rhoArrow_iso : IsIso (rhoArrow p a) := by unfold rhoArrow; infer_instance

@[reassoc] theorem rhoArrow_fst :
    rhoArrow p a ≫ pullback.fst p (rho splitEmbeddings a) = forgetFactor p a := by
  rw [rhoArrow,pullback.map,pullback.lift_fst,Category.comp_id]

@[reassoc] theorem rhoArrow_snd :
    rhoArrow p a ≫ conjugate splitEmbeddings p a = factorStructure p a := by
  rw [rhoArrow,ProjectiveWeil.conjugate,pullback.map,pullback.lift_snd,Category.comp_id]

variable [NumberField K] {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion i]

local notation "W" => structureMap b p (i := i)
local notation "ε" => ProjectiveWeil.evaluation b p (i := i)

theorem productProjection_first :
    (productProjection splitEmbeddings p b (i := i) a).val ≫
      pullback.fst p (rho splitEmbeddings a) = pointAt W a ≫ ε := by
  let t := extensionStructure Ω W
  let z : OverHom (t ≫ fieldExtensionMap (K := k) Ω) W :=
    ⟨extensionProjection Ω W,pullback.condition⟩
  let z' := basePoints W (fieldExtensionMap Ω) t ⟨𝟙 _,Category.id_comp _⟩
  have he : z' = z := Subtype.ext (Category.id_comp _)
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst]
  change ProjectiveWeil.component splitEmbeddings t a ≫ (universalFamily b p z').val = _
  rw [he]
  change ProjectiveWeil.component splitEmbeddings t a ≫ relativeMap K W _ z.property ≫ ε = _
  rw [← Category.assoc,component_at]

theorem projected_counit :
    geometricProjection W p ε (evaluation_over b p) a ≫ rhoArrow p a =
      (productProjection splitEmbeddings p b (i := i) a).val := by
  apply pullback.hom_ext
  · rw [Category.assoc,rhoArrow_fst,geometricProjection_fst,productProjection_first]
  · change (_ ≫ _) ≫ conjugate splitEmbeddings p a = _
    rw [Category.assoc,rhoArrow_snd,geometricProjection_snd]
    exact (productProjection splitEmbeddings p b (i := i) a).property.symm

end
end ConjectureE.Weil
