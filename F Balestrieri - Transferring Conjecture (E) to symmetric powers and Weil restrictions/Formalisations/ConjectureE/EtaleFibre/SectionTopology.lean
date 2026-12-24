import ConjectureE.EtaleFibre.PathExistence

/-! # Continuity of the section induced by a rational point -/

open CategoryTheory CategoryTheory.PreGaloisCategory
open Filter Topology ConjectureE.Hilbert
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω]

theorem open_kernel (C : Cover A) :
    IsOpen ((onFibre (Ω := Ω) C).ker : Set (Fundamental A Ω)) := by
  let F := fibreFunctor A Ω
  have e : ((onFibre (Ω := Ω) C).ker : Set (Fundamental A Ω)) =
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
end ConjectureE.EtaleFibre
