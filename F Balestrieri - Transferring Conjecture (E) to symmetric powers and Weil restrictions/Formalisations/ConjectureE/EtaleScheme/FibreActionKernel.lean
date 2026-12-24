import ConjectureE.EtaleScheme.SchemeSections

/-! # The action on a finite étale fibre has open kernel -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles
namespace ConjectureE.EtaleScheme
open Infinitesimal Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 300000
set_option maxRecDepth 3500

variable {U D V X : Scheme.{0}} {Ω : Type} [Field Ω] {n : ℕ} {f : D ⟶ U}

open CategoryTheory.PreGaloisCategory
variable [IsAlgClosed Ω] {η : Spec (.of Ω) ⟶ U} {J : Type} {m : J → ℕ}

omit [IsAlgClosed Ω] in
theorem open_kernel (C : Cover U) :
    IsOpen ((onFibre (η := η) C).ker : Set (Fundamental η)) := by
  let F := fibreFunctor η
  have e : ((onFibre (η := η) C).ker : Set (Fundamental η)) =
      (fun g => autEmbedding F g C) ⁻¹' {1} := by
    ext g
    change onFibre C g = 1 ↔ autEmbedding F g C = 1
    constructor
    · intro h
      exact Iso.ext (FintypeCat.hom_ext _ _ fun x => DFunLike.congr_fun h x)
    · intro h
      exact Equiv.ext fun x => ConcreteCategory.congr_hom (congrArg Iso.hom h) x
  rw [e]
  exact (isOpen_discrete _).preimage
    ((continuous_apply C).comp (autEmbedding_isClosedEmbedding F).continuous)

end
end ConjectureE.EtaleScheme
