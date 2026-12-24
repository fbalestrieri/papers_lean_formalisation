import ConjectureE.GeometricCohomology.Restriction.AffineRestriction

/-! # Integral consequences of the low-degree restriction theorem -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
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

open Support
variable {P Q R : Set X}

variable {i : Y ⟶ X}

/-- With vanishing first integral homology on the section, the injectivity with
arbitrary coefficients detects surjectivity on second integral homology.
Embed the cokernel into the additive group of a coefficient ring. -/
theorem Restriction.surjective [Subsingleton (integral Y 1)] (h : Restriction i) :
    Function.Surjective (onHomology i 2) := by
  let R := LinearMap.range (onHomology i 2)
  obtain ⟨K,_,b,hb⟩ := coefficient_embedding (integral X 2 ⧸ R)
  haveI := singular_projective X (2-1)
  haveI := singular_projective Y (1-1)
  haveI := Module.Free.of_subsingleton ℤ (integral Y 1)
  obtain ⟨x,hx⟩ := universal_surjective (C := chains X) (n := 2) (b.comp R.mkQ)
  have hz : x = 0 := by
    refine h.two K ?_
    rw [map_zero]
    apply universal_injective (C := chains Y) (K := K) (n := 1)
    rw [map_zero]
    apply LinearMap.ext
    intro z
    rw [universal_pull (Node.Cohomology.push i),hx,LinearMap.comp_apply,R.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero R).mpr (show onHomology i 2 z ∈ R from ⟨z,rfl⟩),
      map_zero,LinearMap.zero_apply]
  intro y
  change y ∈ R
  apply (Submodule.Quotient.mk_eq_zero R).mp
  apply hb
  change (b.comp R.mkQ) y = b 0
  rw [← hx,hz,map_zero,LinearMap.zero_apply,map_zero]

theorem Restriction.one_zero (h : Restriction i)
    (hp : ∀ p : ℕ, p.Prime → Subsingleton (Singular X (ZMod p) 1)) :
    ∀ p : ℕ, p.Prime → Subsingleton (Singular Y (ZMod p) 1) := by
  intro p h₁
  haveI := hp p h₁
  exact (h.one _).2.subsingleton

/-- The singular cohomological assertions for a complex surface section, once
the prime characters vanish on the ambient variety. -/
theorem Restriction.surface [CompactSpace Y] [T2Space Y] (a : Atlas Y)
    (h : Restriction i)
    (hp : ∀ p : ℕ, p.Prime → Subsingleton (Singular X (ZMod p) 1)) :
    Subsingleton (integral Y 1) ∧ Function.Surjective (onHomology i 2) ∧
    (∀ K : Type, ∀ [CommRing K], Subsingleton (Singular Y K 1)) ∧
    Subsingleton (Singular Y ℤ 3) ∧
    (∀ K : Type, ∀ [CommRing K], Function.Injective (restrict i K 2)) ∧
    Module.Finite ℤ (Singular Y ℤ 2 ⧸ LinearMap.range (restrict i ℤ 2)) ∧
    Module.Free ℤ (Singular Y ℤ 2 ⧸ LinearMap.range (restrict i ℤ 2)) := by
  obtain ⟨h₁,h₂,h₃⟩ := one_three a (h.one_zero hp)
  haveI := integral_finite Y a.locally_contractible 2
  exact ⟨h₁,h.surjective,h₂,h₃,h.two,singular_two_free i h.surjective⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
