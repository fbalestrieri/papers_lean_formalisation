import ConjectureE.GeometricCohomology.CochainComplex
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # Exactness in positive degrees over locally contractible spaces -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.SingularSheaf

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {a b c : ℕ}

theorem contract_inclusion (h : LocallyContractibleSpace X) (hx : x ∈ V) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ≤ V) (y : space (V : Set X)),
      Nonempty (TopCat.Homotopy (incl i) (constant (space (W : Set X)) y)) := by
  obtain ⟨S,hs,hS,y,⟨H⟩⟩ := h x V (V.isOpen.mem_nhds hx)
  let W : Opens X := ⟨interior S,isOpen_interior⟩
  let i : (W : Set X) ⊆ S := interior_subset
  exact ⟨W,mem_interior_iff_mem_nhds.mpr hS,Set.Subset.trans i hs,y,
    ⟨H.comp (ContinuousMap.Homotopy.refl (incl i).hom)⟩⟩

theorem represent_cycle (u : Extension.stalk (sheaf X K n) x)
    (hu : (stalkMap (sheafD X K n (n+1)) x).hom u = 0) :
    ∃ (V : Opens X) (hx : x ∈ V) (v : localCochain V K n),
      deriv v = 0 ∧ toStalk hx K n v = u := by
  obtain ⟨P,hp,w,rfl⟩ := represent u
  rw [germ_d,← map_zero (toStalk hp K (n+1))] at hu
  obtain ⟨W,hw,i,j,he⟩ := germ_eq hp hp hu
  rw [map_zero] at he
  exact ⟨W,hw,shrink i K n w,(shrink_deriv i w).trans he,germ_shrink i hw w⟩

theorem positive_stalk_exact (h : LocallyContractibleSpace X)
    (u : Extension.stalk (sheaf X K (n+1)) x)
    (hu : (stalkMap (sheafD X K (n+1) (n+2)) x).hom u = 0) :
    ∃ v, (stalkMap (sheafD X K n (n+1)) x).hom v = u := by
  obtain ⟨V,hx,v,hv,rfl⟩ := represent_cycle u hu
  obtain ⟨W,hw,i,y,⟨H⟩⟩ := contract_inclusion h hx
  letI : Nonempty (space (W : Set X)) := ⟨⟨x,hw⟩⟩
  let c : cocycles (chains (space (V : Set X))) K (n+1) := ⟨v,hv⟩
  have he : restrict (incl i) K (n+1) (cls c) = 0 :=
    (restrict_homotopy H (cls c)).trans (constant_zero _ _ _)
  obtain ⟨w,hw'⟩ := (cls_zero (cycleMap (push (incl i)) (RingHom.id _) (n+1) c)).mp he
  refine ⟨toStalk hw K n w,?_⟩
  exact (germ_d hw w (n+1)).trans
    ((congrArg (toStalk hw K (n+1)) hw').trans (germ_shrink i hw v))

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
