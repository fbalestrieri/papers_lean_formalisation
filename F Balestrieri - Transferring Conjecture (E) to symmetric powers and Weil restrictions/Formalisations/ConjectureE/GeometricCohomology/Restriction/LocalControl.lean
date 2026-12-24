import ConjectureE.GeometricCohomology.Restriction.PrimitiveGluing
import ConjectureE.GeometricCohomology.Restriction.FiniteKernel
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # Local control by finitely generated coefficient subgroups -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

/-- A cocycle is controlled on a subset when it becomes exact nearby
after killing a finitely generated subgroup of coefficients. -/
def Controlled (x : SC (space W) K n) (S : Set E) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (φ : K →ₗ[ℤ] R), (LinearMap.ker φ).FG ∧
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∃ hU : U ⊆ W, Coboundary (cut (incl hU) R n (post φ x))

/-- Uniform control allows successive changes of coefficients along a
finite cover. -/
def UniformControl (x : SC (space W) K n) (S : Set E) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : K →ₗ[ℤ] R), Controlled (post φ x) S

theorem Controlled.mono {x : SC (space W) K n} (h : Controlled x S) (ht : T ⊆ S) :
    Controlled x T := by
  obtain ⟨R,_,φ,hφ,U,hU,hs,hu,he⟩ := h
  exact ⟨R,inferInstance,φ,hφ,U,hU,ht.trans hs,hu,he⟩

theorem Controlled.of_post {x : SC (space W) K n} {φ : K →ₗ[ℤ] L}
    (hφ : (LinearMap.ker φ).FG) (h : Controlled (post φ x) S) :
    Controlled x S := by
  obtain ⟨R,_,ψ,hψ,U,hU,hs,hu,he⟩ := h
  exact ⟨R,inferInstance,ψ.comp φ,finite_kernel_comp hφ hψ,U,hU,hs,hu,he⟩

theorem UniformControl.empty (x : SC (space W) K n) : UniformControl x ∅ := by
  intro R _ φ
  refine ⟨R,inferInstance,LinearMap.id,by rw [LinearMap.ker_id]; exact Submodule.fg_bot,
    ∅,isOpen_empty,Set.Subset.rfl,Set.empty_subset _,?_⟩
  have hz (y : SC (space (∅ : Set E)) R n) : y = 0 := by
    refine simplex_ext (P := Sing (space (∅ : Set E))) ?_
    intro σ
    exact False.elim (morph σ (ULift.up (vertices n 0))).property
  exact ⟨0,(map_zero _).trans (hz _).symm⟩

theorem controlled_of_contraction (x : SC (space W) K n) (hx : deriv x = 0)
    (hU : IsOpen U) (hu : U ⊆ W) (y : space W)
    (H : TopCat.Homotopy (incl hu) (constant (space U) y)) : Controlled x U := by
  let c : (Sing (space W)) _⦋n⦌ := ULift.up (constant (Domain n) y)
  obtain ⟨R,_,φ,hφ,he⟩ := kill_coefficient (x (simplex (Sing (space W)) c))
  refine ⟨R,inferInstance,φ,hφ,U,hU,Set.Subset.rfl,hu,?_⟩
  let z : cocycles (chains (space W)) R n := ⟨post φ x,post_closed φ hx⟩
  have hz : cycleMap (Node.Cohomology.push (constant (space U) y)) (RingHom.id _) n z = 0 := by
    refine Subtype.ext (simplex_ext (P := Sing (space U)) ?_)
    intro σ
    exact (cut_apply _ (post φ x) σ).trans he
  apply (cls_zero (cycleMap (Node.Cohomology.push (incl hu)) (RingHom.id _) n z)).mp
  change restrict (incl hu) R n (cls z) = 0
  rw [restrict_homotopy H]
  change cls (cycleMap (Node.Cohomology.push (constant (space U) y)) (RingHom.id _) n z) = 0
  rw [hz,cls,map_zero]

theorem uniformControl_near (h : LocallyContractibleSpace E) (hW : IsOpen W)
    (x : SC (space W) K n) (hx : deriv x = 0) (z : E) (hz : z ∈ W) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ UniformControl x U := by
  obtain ⟨S,hs,hS,y,⟨H⟩⟩ := h z W (hW.mem_nhds hz)
  let i : interior S ⊆ S := interior_subset
  refine ⟨interior S,isOpen_interior,mem_interior_iff_mem_nhds.mpr hS,?_⟩
  intro R _ φ
  exact controlled_of_contraction _ (post_closed φ hx) isOpen_interior (i.trans hs) y
    (H.comp (ContinuousMap.Homotopy.refl (incl i).hom))

end
end ConjectureE.GeometricCohomology.Lefschetz
