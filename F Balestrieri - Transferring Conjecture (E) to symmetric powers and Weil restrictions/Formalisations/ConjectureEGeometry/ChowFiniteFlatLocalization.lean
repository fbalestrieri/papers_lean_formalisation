import ConjectureEGeometry.ChowRamifiedPullback
import ConjectureEGeometry.PrincipalBaseChangeCompletion

/-! # Scalar extension commutes with finite flat cycle pullback

Lengths multiply for successive local maps when the last ring is flat over
the middle ring. Above a closed point, characteristic-zero scalar extension
has fibre length one. Applying multiplicativity on both sides of the
base-change square preserves the ramification coefficient.
-/
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace ConjectureEGeometry.FlatCurvePullback
open ZeroCycles ZeroCycles.Localization PrincipalBaseChange
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

theorem fibreLength_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) [Flat g] (f : Y ⟶ X) (z : Z) :
    fibreLength (g ≫ f) z = fibreLength f (g z) * fibreLength g z := by
  let A := Y.presheaf.stalk (g z)
  let B := Z.presheaf.stalk z
  letI : Algebra A B := (g.stalkMap z).hom.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (g.stalkMap z).hom)
  haveI : Module.Flat A B := Flat.stalkMap g z
  let J := localFibreIdeal f (g z)
  have eq : localFibreIdeal (g ≫ f) z = J.map (algebraMap A B) := by
    change Ideal.map ((g ≫ f).stalkMap z).hom _ = _
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp, ← Ideal.map_map]; rfl
  change (Module.length B (B ⧸ localFibreIdeal (g ≫ f) z)).toNat = _
  rw [eq, (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J).toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange, ENat.toNat_mul]
  rfl

variable {k : Type u} [Field k] [CharZero k] (F : Type u) [Field F] [Algebra k F]
    {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Flat f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
local notation "g" => LocalBaseChange.map F f s
local notation "πY" => extensionProjection F (f ≫ s)
local notation "πX" => extensionProjection F s

instance finite_changed : IsFinite g := MorphismProperty.of_isPullback (LocalBaseChange.isPullback_map F f s).flip inferInstance
instance flat_changed : Flat g := MorphismProperty.of_isPullback (LocalBaseChange.isPullback_map F f s).flip inferInstance

theorem scalar_fibreLength_one (y : scalarExtension F s) (closed : IsClosed {πX y}) :
    fibreLength πX y = 1 := by
  let B := (scalarExtension F s).presheaf.stalk y
  haveI : IsSimpleModule B (B ⧸ maximalIdeal B) := isSimpleModule_iff_quot_maximal.mpr
    ⟨_,maximalIdeal.isMaximal B,⟨LinearEquiv.refl B _⟩⟩
  unfold fibreLength localFibreIdeal
  rw [projection_map_maximalIdeal F s y closed, Module.length_eq_one]
  rfl

private theorem closed_of_finite_image {A B : Scheme.{u}} (e : A ⟶ B) [IsFinite e] (y : A)
    (hy : IsClosed ({e y} : Set B)) : IsClosed ({y} : Set A) := by
  let T := e ⁻¹' ({e y} : Set B)
  haveI : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp (e.isDiscrete_preimage_singleton (e y))
  let z : T := ⟨y,rfl⟩
  simpa only [Set.image_singleton] using (hy.preimage e.continuous).isClosedEmbedding_subtypeVal.isClosedMap
    ({z} : Set T) isClosed_singleton

/-- Scalar extension leaves a closed-point fibre multiplicity unchanged even
at ramification points of a finite flat map. -/
theorem fibreLength_localize (y : scalarExtension F (f ≫ s)) (closed : IsClosed {πY y}) :
    fibreLength g y = fibreLength f (πY y) := by
  have eq : πX (g y) = f (πY y) := congrArg (fun h : scalarExtension F (f ≫ s) ⟶ X => h y) (LocalBaseChange.map_projection F f s)
  have hx : IsClosed {πX (g y)} := by rw [eq]; simpa only [Set.image_singleton] using f.isClosedMap _ closed
  have compare := congrArg (fun h => fibreLength h y) (LocalBaseChange.map_projection F f s)
  change fibreLength (g ≫ πX) y = fibreLength (πY ≫ f) y at compare
  rw [fibreLength_comp, fibreLength_comp, scalar_fibreLength_one F s (g y) hx,
    scalar_fibreLength_one F (f ≫ s) y closed, one_mul, mul_one] at compare
  exact compare

theorem pullCycles_localize (z : ZeroCycles.Cycle X) :
    pullCycles g (localize F s z) = localize F (f ≫ s) (pullCycles f z) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  change FreeAbelianGroup.coeff y (pullCycles g _) = FreeAbelianGroup.coeff y (localize _ _ _)
  rw [coeff_pullCycles]
  have eq : πX (g y.val) = f (πY y.val) := congrArg (fun h : scalarExtension F (f ≫ s) ⟶ X => h y.val) (LocalBaseChange.map_projection F f s)
  by_cases hy : IsClosed ({πY y.val} : Set Y)
  · let t : ClosedPoint Y := ⟨_,hy⟩
    rw [coeff_localize F (f ≫ s) y t rfl, coeff_pullCycles, fibreLength_localize F f s y.val hy,
      coeff_localize F s (imagePoint g y) (imagePoint f t) eq]
  · have hx : ¬ IsClosed ({πX (g y.val)} : Set X) := by
      rw [eq]
      exact fun h => hy (closed_of_finite_image f _ h)
    rw [coeff_localize_nonclosed F (f ≫ s) y hy, coeff_localize_nonclosed F s (imagePoint g y) hx, zero_mul]

end
end ConjectureEGeometry.FlatCurvePullback
