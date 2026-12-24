import ConjectureEGeometry.WeilSplitProduct

/-! # Properness of the Weil restriction

Over an algebraic closure, the Weil restriction is a finite product of proper
conjugate varieties. Properness descends along this field extension.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem proper_of_product {S : Scheme.{u}} {J : Type u} [Finite J] (g : J → Over S)
    (hg : ∀ j, IsProper (g j).hom) (c : Fan g) (hc : IsLimit c) : IsProper c.pt.hom := by
  let P : MorphismProperty Scheme.{u} := @IsProper
  haveI : P.HasOfPostcompProperty P := MorphismProperty.HasOfPostcompProperty.of_le P (@IsSeparated) (by intro A B f hf; exact hf.toIsSeparated)
  let U (j : J) : P.Over ⊤ S := ⟨g j,hg j⟩
  let G := MorphismProperty.Over.forget P ⊤ S
  let hlim := isLimitOfHasProductOfPreservesLimit G U
  let e := hc.conePointUniqueUpToIso hlim
  haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  have h : IsProper ((G.obj (∏ᶜ U)).hom) := (∏ᶜ U).prop
  exact (MorphismProperty.cancel_left_of_respectsIso (P := P) e.hom.left _).mpr h |> fun H => (Over.w e.hom) ▸ H

variable {k K σ : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i] [IsProper p]

/-- The projective Weil restriction of a proper target is proper over the base field. -/
instance restriction_proper : IsProper (structureMap b p (i := i)) := by
  let L := AlgebraicClosure k
  letI : Module.Finite k K := Module.Finite.of_basis b
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let e := splitting (k := k) (K := K) (L := L)
  haveI : IsProper (extensionStructure L (structureMap b p (i := i))) :=
    proper_of_product (fun j => Over.mk (conjugate e p j)) (fun _ => inferInstanceAs (IsProper (pullback.snd p _))) _ (productLimit e p b)
  exact proper_of_fieldExtension L _

end
end ConjectureEGeometry.ProjectiveWeil
