import ConjectureE.GeometricCohomology.Restriction.AffineLefschetz

/-! # Restriction through a sequence of affine complements -/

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

open Topology
variable {Z : TopCat.{0}} {i : Y ⟶ X} {j : Z ⟶ Y}

/-- The low-degree cohomological Lefschetz conclusions, with arbitrary coefficients. -/
structure Restriction (i : Y ⟶ X) : Prop where
  zero : ∀ (K : Type) [CommRing K], Function.Surjective (restrict i K 0)
  one : ∀ (K : Type) [CommRing K], Function.Bijective (restrict i K 1)
  two : ∀ (K : Type) [CommRing K], Function.Injective (restrict i K 2)

theorem Restriction.comp (hi : Restriction i) (hj : Restriction j) :
    Restriction (j ≫ i) := by
  have he (K : Type) [CommRing K] (n : ℕ) :
      ⇑(restrict (j ≫ i) K n) = (restrict j K n) ∘ (restrict i K n) :=
    funext (restrict_comp j i)
  constructor
  · intro K _
    rw [he]; exact (hj.zero _).comp (hi.zero _)
  · intro K _
    rw [he]; exact (hj.one _).comp (hi.one _)
  intro K _
  rw [he]; exact (hj.two _).comp (hi.two _)

theorem Restriction.iso (r : X ⟶ Y) (a : i ≫ r = 𝟙 Y) (b : r ≫ i = 𝟙 X) :
    Restriction i := by
  have H (K : Type) [CommRing K] (n : ℕ) : Function.Bijective (restrict i K n) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨restrict r K n,fun x => ?_,fun y => ?_⟩
    · rw [← restrict_comp,b,restrict_id]
    rw [← restrict_comp,a,restrict_id]
  exact ⟨fun K _ => (H K _).2,fun K _ => H K _,fun K _ => (H K _).1⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [InnerProductSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [ProperSpace V] {G : X → V}

theorem Affine.restriction [CompactSpace X] [T2Space X]
    [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace Y]
    (hi : IsEmbedding i) (h : Affine (Set.range i)ᶜ G) : Restriction i := by
  let P := Set.range i
  let e : Y ≃ₜ P := hi.toHomeomorph
  haveI : StronglyLocallyContractibleSpace P :=
    e.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
  have H := h.lefschetz StronglyLocallyContractibleSpace.locallyContractible
    StronglyLocallyContractibleSpace.locallyContractible
  have hp : Restriction (Support.sub P) :=
    ⟨fun K _ => (H K).1,fun K _ => (H K).2.1,fun K _ => (H K).2.2⟩
  let a : Y ⟶ space P := TopCat.ofHom ⟨e,e.continuous⟩
  let b : space P ⟶ Y := TopCat.ofHom ⟨e.symm,e.symm.continuous⟩
  have ha : Restriction a := Restriction.iso b
    (by ext y; exact e.symm_apply_apply y)
    (by ext z; exact congrArg Subtype.val (e.apply_symm_apply z))
  have he : a ≫ Support.sub P = i := by ext; rfl
  exact he ▸ hp.comp ha

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
