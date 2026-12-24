import ConjectureE.Weil.GeometricProjections
import ConjectureE.SheafLift.KummerDegree
import ConjectureE.SheafLift.KummerCoproduct
import Mathlib.RingTheory.Henselian

/-! # Restriction of a Kummer transfer to an algebraic closure -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 380000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

open ProjectiveWeil WeilEvaluation
attribute [local instance] projection_lfp
variable [CharZero k] [Module.Finite k K] [IsAlgClosed Ω] [Fintype (K →ₐ[k] Ω)]

theorem split_transfer (b : H (scalarExtension K s) n 2) :
    rootsPullback (extensionProjection Ω s) n 2 (tr (extensionProjection K s) n 2 b) =
      ∑ a : K →ₐ[k] Ω, rootsPullback (pointAt s a) n 2 b := by
  let t := extensionStructure Ω s
  let g := extensionProjection Ω s
  let q := t ≫ fieldExtensionMap (K := k) Ω
  have he : g ≫ s = q := pullback.condition
  let u := relativeMap K s g he
  let v := extensionProjection K q
  let j := ProjectiveWeil.component (k := k) (K := K) splitEmbeddings t
  have hv (a : K →ₐ[k] Ω) : j a ≫ v = 𝟙 _ := component_projection ..
  haveI (a : K →ₐ[k] Ω) : IsIso (j a ≫ v) := by rw [hv]; infer_instance
  have sq : IsPullback u v (extensionProjection K s) g := relative_square s q g he
  rw [RootTrace.base_change sq,RootTrace.coproduct v j (componentColimit splitEmbeddings t)]
  apply Finset.sum_congr rfl
  intro a _
  rw [RootTrace.congr _ _ _ (hv a),iso_tr,IsIso.inv_id,rootsPullback_id,
    AddMonoidHom.id_apply,← AddMonoidHom.comp_apply,← rootsPullback_comp,component_at]

def transferRoots (n : ℕ) : H X n 2 →+ H R n 2 :=
  (tr (extensionProjection K s) n 2).comp (rootsPullback f n 2)

theorem split_transferRoots (b : H X n 2) :
    rootsPullback (extensionProjection Ω s) n 2 (transferRoots s f n b) =
      ∑ a : K →ₐ[k] Ω, rootsPullback (geometricProjection s p f hf a) n 2
        (rootsPullback (forgetFactor p a) n 2 b) := by
  rw [transferRoots,AddMonoidHom.comp_apply,split_transfer]
  apply Finset.sum_congr rfl
  intro a _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,
    ← AddMonoidHom.comp_apply,← rootsPullback_comp,geometricProjection_fst]

end
end ConjectureE.Weil
