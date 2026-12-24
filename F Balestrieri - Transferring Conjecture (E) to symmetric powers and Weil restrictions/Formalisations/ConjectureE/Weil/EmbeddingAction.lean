import ConjectureE.Weil.EmbeddingDescent

/-! # The Galois action on a sum of Kummer pullbacks -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 420000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

variable (u : OrbitClasses (k := k) p Ω n) (g : Gal(Ω/k))

def translateOrbit (b : K →ₐ[k] Ω) : H (factorSpace p b) n 2 :=
  rootsPullback (conjugateArrow p (g.symm.toAlgHom.comp b) b g
    (AlgHom.ext (fun x => g.apply_symm_apply (b x)))) n 2 (u _)

theorem translateOrbit_apply (b : K →ₐ[k] Ω) (h : g.toAlgHom.comp a = b) :
    translateOrbit p u g b = rootsPullback (conjugateArrow p a b g h) n 2 (u a) := by
  have he : a = g.symm.toAlgHom.comp b := by
    rw [← h]
    exact AlgHom.ext fun x => (g.symm_apply_apply (a x)).symm
  subst a
  rfl

variable [Module.Finite k K]

def orbitSum (hf : f ≫ p = extensionStructure K s)
    (v : OrbitClasses (k := k) p Ω n) : H (scalarExtension Ω s) n 2 :=
  ∑ a : K →ₐ[k] Ω, rootsPullback (geometricProjection s p f hf a) n 2 (v a)

theorem translateOrbit_sum :
    orbitSum s p f hf (translateOrbit p u g) =
      rootsPullback (scalarAutomorphism s g) n 2 (orbitSum s p f hf u) := by
  unfold orbitSum
  rw [map_sum]
  symm
  apply Fintype.sum_equiv ((AlgEquiv.refl : K ≃ₐ[k] K).arrowCongr g)
  intro a
  let b := ((AlgEquiv.refl : K ≃ₐ[k] K).arrowCongr g) a
  have h : g.toAlgHom.comp a = b := rfl
  rw [translateOrbit_apply p a u g b h,
    ← AddMonoidHom.comp_apply,← rootsPullback_comp,projection_conjugate s p f hf a b g h,
    rootsPullback_comp,AddMonoidHom.comp_apply]

end
end ConjectureE.Weil
