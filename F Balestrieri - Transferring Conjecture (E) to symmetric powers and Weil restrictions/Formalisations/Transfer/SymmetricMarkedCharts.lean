import Transfer.SymmetricMarkedGluing
import ConjectureEGeometry.GlobalCycles

/-! # The two projections from a marked symmetric power

The first projection is evaluation as already used for the marked fibre.
The second is deletion of the marked entry, defined on the chart algebras
and then glued. Their product map on each chart is an open immersion. -/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ProjectiveQuotient AffineSymmetricPower SymmetricPowerCharts
namespace ConjectureE.Transfer.Configuration.Marked
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 2200

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin n)))

theorem affine_cartesian [CharZero k] (j : Fin (n+1)) :
    IsPullback (markedPointMap k A _ j)
      (Spec.map (CommRingCat.ofHom (omitFixed (k := k) (A := A) j).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (fixedChart k A G)))) := by
  let e := (factorEquiv (k := k) (A := A) j).toRingEquiv.toCommRingCatIso
  apply isPullback_SpecMap_of_isPushout
  refine (CommRingCat.isPushout_tensorProduct k A (fixedChart k A G)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change assembleMarked (k := k) (A := A) j (a ⊗ₜ[k] 1) = markedCoordinate k A _ j a
    rw [assembleMarked,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change assembleMarked (k := k) (A := A) j (1 ⊗ₜ[k] b) = omitFixed j b
  rw [assembleMarked,Algebra.TensorProduct.lift_tmul,map_one,one_mul]

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} {X : Scheme} (p : X ⟶ Spec (.of k))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    (j : Fin (n+1))
local notation "H" => stabilizer j
local notation "s" => quotientStructure p (i := i) G

abbrev omitChart (U : ProjectiveChart i) : chartObj p H U ⟶ chartObj p G U :=
  Spec.map (CommRingCat.ofHom (omitFixed (k := k) (A := sections p U) j).toRingHom)

def omitTransform : diagram p H (i := i) ⟶ diagram p (i := i) G where
  app U := omitChart p j U
  naturality {U V} f := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom
      (omitFixed_map j (restriction p (leOfHom f)))))

/-- The remaining n entries of a marked (n+1)-tuple as an unordered tuple. -/
abbrev residualTuple : globalQuotient p (i := i) H ⟶ globalQuotient p (i := i) G :=
  colimMap (omitTransform p j)

@[reassoc] theorem chart_residual (U : ProjectiveChart i) :
    chartInclusion p H U ≫ residualTuple p j = omitChart p j U ≫ chartInclusion p G U :=
  ι_colimMap _ _

theorem residual_over : residualTuple p (i := i) j ≫ s = quotientStructure p H := by
  apply colimit.hom_ext
  intro U
  rw [chart_residual_assoc,chart_structure,chart_structure,omitChart,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (omitFixed (k := k) (A := sections p U) j).comp_algebraMap)

def productMap : globalQuotient p (i := i) H ⟶ pullback p s :=
  pullback.lift (ProjectiveQuotient.evaluation p j) (residualTuple p j)
    ((evaluation_over p j).trans (residual_over p j).symm)

@[reassoc] theorem productMap_fst :
    productMap p (i := i) j ≫ pullback.fst p s = ProjectiveQuotient.evaluation p j :=
  pullback.lift_fst ..

@[reassoc] theorem productMap_snd :
    productMap p (i := i) j ≫ pullback.snd p s = residualTuple p j :=
  pullback.lift_snd ..

theorem chart_image [CharZero k] (U : ProjectiveChart i) :
    IsOpenImmersion (chartInclusion p H U ≫ productMap p j) ∧
      Set.range (chartInclusion p H U ≫ productMap p j) =
        pullback.fst p s ⁻¹' (U.val : Set X) ∩
        pullback.snd p s ⁻¹' Set.range (chartInclusion p G U) := by
  rw [← (chart_affine U).range_fromSpec]
  apply product_range (affine_cartesian (k := k) (A := sections p U) j)
    _ _ (affineChart_over p U) (chart_structure p G U)
  · rw [Category.assoc,productMap_fst,chart_evaluation]
  rw [Category.assoc,productMap_snd,chart_residual]

end
end ConjectureE.Transfer.Configuration.Marked
