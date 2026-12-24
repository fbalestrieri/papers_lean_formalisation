import ConjectureE.GeometricCohomology.SubspaceCover

/-! # Additive changes of coefficients and local coboundaries -/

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

/-- Change coefficients by an arbitrary additive map. This allows successive
quotients by finitely generated additive subgroups. -/
abbrev post (φ : K →ₗ[ℤ] L) (x : SC X K n) : SC X L n := φ.comp x

theorem post_cut (φ : K →ₗ[ℤ] L) (j : Y ⟶ X) (x : SC X K n) :
    post φ (cut j K n x) = cut j L n (post φ x) := rfl

theorem post_deriv (φ : K →ₗ[ℤ] L) (x : SC X K n) :
    post φ (deriv x) = deriv (post φ x) := rfl

theorem post_closed (φ : K →ₗ[ℤ] L) {x : SC X K n} (hx : deriv x = 0) :
    deriv (post φ x) = 0 := by
  rw [← post_deriv,hx]
  exact LinearMap.comp_zero _

theorem cut_closed (j : Y ⟶ X) {x : SC X K n} (hx : deriv x = 0) :
    deriv (cut j K n x) = 0 := by rw [← cut_deriv,hx,map_zero]

theorem cut_d (j : Y ⟶ X) (x : SC X K n) (m : ℕ) :
    cut j K m (Node.Cohomology.d (chains X) K n m x) =
      Node.Cohomology.d (chains Y) K n m (cut j K n x) :=
  (d_map (Node.Cohomology.push j) (RingHom.id K) x m).symm

def Coboundary (x : SC X K n) : Prop :=
  ∃ y : SC X K (n-1), Node.Cohomology.d (chains X) K (n-1) n y = x

theorem Coboundary.zero : Coboundary (0 : SC X K n) := ⟨0,map_zero _⟩

theorem Coboundary.post {x : SC X K n} (h : Coboundary x) (φ : K →ₗ[ℤ] L) :
    Coboundary (post φ x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨φ.comp y,rfl⟩

theorem Coboundary.cut {x : SC X K n} (h : Coboundary x) (j : Y ⟶ X) :
    Coboundary (cut j K n x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨_,(cut_d j y n).symm⟩

theorem Coboundary.zero_degree {x : SC X K 0} (h : Coboundary x) : x = 0 := by
  obtain ⟨y,rfl⟩ := h
  apply LinearMap.ext
  intro z
  rw [Node.Cohomology.d_apply,show (chains X).d 0 (0-1) = 0 from (chains X).shape 0 0 (by decide),
    ModuleCat.hom_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem Coboundary.cut_of_subset {x : SC (space U) K n}
    {hV : V ⊆ U} (h : Coboundary (Node.Excision.cut (incl hV) K n x)) (hW : W ⊆ V) :
    Coboundary (Node.Excision.cut (incl (hW.trans hV)) K n x) := by
  have H := h.cut (incl hW)
  rw [← cut_comp] at H
  exact H

end
end ConjectureE.GeometricCohomology.Lefschetz
