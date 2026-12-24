import ConjectureE.SymmetricModels.DiscAction
import ConjectureE.BrauerGeometry.TraceConstants

/-! # Ordered arcs through the generic point with two independent inertia permutations -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

theorem two_actions (p : X ⟶ space k) [Smooth p] [GeometricallyIntegral p]
    [AlgebraicGeometry.IsIntegral X] [Nontrivial X] [CharZero k]
    {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (hij : i ≠ j) (β : Equiv.Perm ι)
    (hβ : β = 1 ∨ ∃ l m, β = Equiv.swap l m ∧ l ≠ m ∧ l ≠ i ∧ l ≠ j ∧ m ≠ i ∧ m ≠ j) :
    ∃ (D : TwoStep k) (a : ι → (space D.outer.E ⟶ X)),
      Function.Injective a ∧
      (∀ l, a l ≫ p = spec (algebraMap k D.outer.E)) ∧
      (∀ l, spec D.outer.τ.toAlgHom.toRingHom ≫ a l = a (Equiv.swap i j l)) ∧
      ∀ l, spec D.υ.toAlgHom.toRingHom ≫ a l = a (β l) := by
  let L := X.functionField
  letI : Algebra k L := (Spec.preimage (genericMorphism X ≫ p)).hom.toAlgebra
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let u := spec (algebraMap k L)
  have he : u = genericMorphism X ≫ p := Spec.map_preimage _
  have h : Constants k L := function_scalar p he
  let q := pullback.snd p u
  let v := pullback.fst p u
  let x := pullback.lift (genericMorphism X) (𝟙 _) (show genericMorphism X ≫ p = 𝟙 _ ≫ u
    by rw [Category.id_comp,he])
  have hx : x ≫ q = 𝟙 _ := pullback.lift_snd ..
  haveI : AlgebraicGeometry.IsIntegral (pullback p u) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) L u
  haveI : Nontrivial ↥(pullback p u) := v.surjective.nontrivial
  haveI := isClosedImmersion_of_comp_eq_id q x hx
  obtain ⟨a⟩ := based q x hx
  obtain ⟨b,hb,hb',hs,ht⟩ := actions h a hij (show Second i j β from hβ)
  have hc : v ≫ p = q ≫ u := pullback.condition
  refine ⟨two h,fun l => b l ≫ v,?_,?_,?_,?_⟩
  · intro l m e
    apply hb
    exact pullback.hom_ext e ((hb' l).trans (hb' m).symm)
  · intro l
    rw [Category.assoc,hc,← Category.assoc,hb']
    exact (spec_comp (algebraMap k L) _).trans
      (congrArg spec (IsScalarTower.algebraMap_eq k L (SeriesField (SeriesField L))).symm)
  · intro l; rw [←Category.assoc,hs]
  intro l; rw [←Category.assoc,ht]

end Arcs
end
end ConjectureE.Symmetric
