import ConjectureE.GeometricCohomology.Restriction.IntegralVanishing
import Mathlib.Algebra.Field.ZMod
import ConjectureE.GeometricCohomology.Restriction.FieldDuality

/-! # Integral degree-three vanishing for compact four-manifolds -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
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

theorem Atlas.locally_contractible (a : Atlas X) : LocallyContractibleSpace X := by
  haveI : StronglyLocallyContractibleSpace X := by
    constructor
    intro x
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨V,hV,hv,hx⟩ := mem_nhds_iff.mp hU
    obtain ⟨W,hw,hy,i⟩ := a x _ hv hx
    refine ⟨W,hw.opened.mem_nhds hy,?_,i.trans hV⟩
    obtain ⟨f,hf,rfl⟩ := hw
    exact hf.isEmbedding.toHomeomorph.symm.contractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- On a closed topological four-manifold, vanishing of integral first
homology forces vanishing of integral third cohomology. -/
theorem poincare_integral [CompactSpace X] [T2Space X] (a : Atlas X)
    [Subsingleton (integral X 1)] : Subsingleton (Singular X ℤ 3) := by
  haveI := singular_projective X 2
  haveI := singular_projective X (2-1)
  haveI := integral_finite X a.locally_contractible 2
  haveI := integral_finite X a.locally_contractible 3
  apply cohomology_zero_of_prime (C := chains X) (n := 2)
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact poincare_one_three a (ZMod p)

theorem one_three [CompactSpace X] [T2Space X] (a : Atlas X)
    (h : ∀ p : ℕ, p.Prime → Subsingleton (Singular X (ZMod p) 1)) :
    Subsingleton (integral X 1) ∧
      (∀ K : Type, ∀ [CommRing K], Subsingleton (Singular X K 1)) ∧
      Subsingleton (Singular X ℤ 3) := by
  haveI := integral_finite X a.locally_contractible 1
  haveI := integral_zero_of_prime h
  exact ⟨inferInstance,fun K _ => singular_one X K,poincare_integral a⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
