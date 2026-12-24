import ConjectureE.SheafLift.RestrictionDescent
import ConjectureE.SheafLift.AffineBrauerInjection

/-! # Brauer injectivity on smooth integral varieties in characteristic zero -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

open ChowFiniteOrder
variable {X Y : Scheme.{0}} {k : Type} [Field k] [CharZero k]
    [IsIntegral X] (p : X ⟶ space k) [Smooth p]

include p in
theorem open_brauer_injective [Nonempty Y] (j : Y ⟶ X) [IsOpenImmersion j] :
    Function.Injective (brauerPullback j) := by
  let U : X.Etale := MorphismProperty.Over.mk ⊤ j (inferInstance : Etale j)
  haveI : Mono U.hom := inferInstanceAs (Mono j)
  haveI : Nonempty U.left := ‹Nonempty Y›
  let i : U ⟶ Brauer.topTest X := MorphismProperty.Over.homMk j (Category.comp_id _)
  haveI : IsOpenImmersion i.left := ‹IsOpenImmersion j›
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  obtain ⟨a,ha⟩ := represented b.val
  obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _ _).mp b.property)
  apply Subtype.ext
  change b.val = 0
  rw [← ha,← cohom_value]
  apply cohom_vanish.mpr
  apply Support.lift_from_open p _ hn _ i
  · rw [res_value]
    apply Restriction.lift_of_pull_zero
    rw [ha]
    exact congrArg Subtype.val hb
  · rw [cohom_value,ha]
    exact ht

include p in
theorem generic_brauer_injective : Function.Injective (brauerPullback (genericMorphism X)) := by
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty U := ⟨⟨_,hx⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen X U hu
  let i := spec (algebraMap Γ(X,U) X.functionField)
  have he : i ≫ hu.fromSpec = genericMorphism X := hu.fromSpecStalk_eq_fromSpecStalk hx
  rw [← he,brauerPullback_comp]
  exact (affine_generic_injective (hu.fromSpec ≫ p) X.functionField).comp
    (open_brauer_injective p hu.fromSpec)

end
end ConjectureE.SheafLift
