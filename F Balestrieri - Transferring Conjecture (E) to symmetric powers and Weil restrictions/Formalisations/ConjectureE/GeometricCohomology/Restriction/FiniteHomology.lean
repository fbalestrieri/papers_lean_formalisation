import ConjectureE.GeometricCohomology.Restriction.CompactControl
import ConjectureE.GeometricCohomology.Restriction.LowDegree

/-! # Finite generation of integral singular homology -/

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

theorem cut_id (x : SC X K n) : cut (𝟙 X) K n x = x := by
  refine simplex_ext (P := Sing X) ?_
  intro σ
  exact cut_apply (𝟙 X) x σ

theorem kill_compact [CompactSpace X] [T2Space X] (lc : LocallyContractibleSpace X)
    (x : SC X K n) (hx : deriv x = 0) :
    ∃ (R : Type) (_ : CommRing R) (φ : K →ₗ[ℤ] R), (LinearMap.ker φ).FG ∧
      Coboundary (post φ x) := by
  let i : space (Set.univ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨R,_,φ,hφ,U,_,hs,hu,he⟩ := controlled_compact lc isOpen_univ _
    (cut_closed i hx) isCompact_univ Set.Subset.rfl
  let j : X ⟶ space U := TopCat.ofHom
    ⟨fun z => ⟨z,hs (Set.mem_univ _)⟩,continuous_id.subtype_mk _⟩
  have h := he.cut j
  rw [post_cut,← cut_comp,← cut_comp,show (j ≫ incl hu) ≫ i = 𝟙 X from rfl,cut_id] at h
  exact ⟨R,inferInstance,φ,hφ,h⟩

/-- Finite generation in every degree, without choosing a triangulation.
Apply compact coefficient control to a cocycle representing an additive
embedding of integral homology into a ring. The embedding has image in
the finitely generated kernel. -/
theorem integral_finite (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    (lc : LocallyContractibleSpace X) (n : ℕ) : Module.Finite ℤ (integral X n) := by
  obtain ⟨K,_,b,hb⟩ := coefficient_embedding (integral X n)
  haveI := singular_projective X (n-1)
  obtain ⟨x,hx⟩ := universal_surjective (C := chains X) (n := n) b
  obtain ⟨u,rfl⟩ := (boundaries (chains X) K n).mkQ_surjective x
  obtain ⟨R,_,φ,hφ,y,hy⟩ := kill_compact lc u.val u.property
  haveI := Module.Finite.iff_fg.mpr hφ
  have hk (z : integral X n) : b z ∈ LinearMap.ker φ := by
    obtain ⟨v,rfl⟩ := (LinearMap.range (boundaryInto (chains X) n)).mkQ_surjective z
    rw [← hx]
    change post φ u.val v.val = 0
    rw [← hy,Node.Cohomology.d_apply,show ((chains X).d n (n-1)).hom v.val = 0 from
      v.property,map_zero]
  exact Module.Finite.of_injective (b.codRestrict _ hk)
    (fun _ _ h => hb (congrArg Subtype.val h))

end
end ConjectureE.GeometricCohomology.Lefschetz
