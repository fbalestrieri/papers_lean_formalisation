import ConjectureE.SheafLift.BrauerInjection
import ConjectureE.CurveMap.IntegralGeneric
import ConjectureE.SheafLift.AffineLineBrauer

/-! # Restricting Brauer classes to generic fibres -/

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

open ChowFiniteOrder CurveMap
variable {X Y T S : Scheme.{0}} {k : Type} [Field k] [CharZero k]
    [IsIntegral X] [IsIntegral Y] (p : X ⟶ space k) [Smooth p]

include p in
theorem generic_fibre_injective {f : T ⟶ X} [Smooth f] [IsIntegral T]
    {i : S ⟶ T} {a : S ⟶ Spec X.functionField} (sq : IsPullback i a f (genericMorphism X)) :
    Function.Injective (brauerPullback i) := by
  haveI := open_dominant_map f
  let j := sq.lift (genericMorphism T) (genericMap f) (pull_spec f).symm
  have hj : j ≫ i = genericMorphism T := sq.lift_fst ..
  exact Function.Injective.of_comp (f := brauerPullback j) (by
    change Function.Injective ((brauerPullback j).comp (brauerPullback i))
    rw [← brauerPullback_comp,hj]
    exact generic_brauer_injective (f ≫ p))

include p in
theorem surjective_of_generic_fibre {f : T ⟶ X} [Smooth f]
    {i : S ⟶ T} {a : S ⟶ Spec X.functionField} [IsIntegral S]
    (sq : IsPullback i a f (genericMorphism X))
    (s : X ⟶ T) (hs : s ≫ f = 𝟙 X)
    (h : Function.Surjective (brauerPullback a)) :
    Function.Surjective (brauerPullback f) := by
  haveI := generic_dominant X
  haveI : IsIntegral T := integral_of_flat_pullback sq.flip
  let g := genericMorphism X
  let t := sq.lift (g ≫ s) (𝟙 _) (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have ht : t ≫ i = g ≫ s := sq.lift_fst ..
  have ha : t ≫ a = 𝟙 _ := sq.lift_snd ..
  intro b
  obtain ⟨c,hc⟩ := h (brauerPullback i b)
  have e : brauerPullback g (brauerPullback s b) = c := by
    rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,← ht,brauerPullback_comp,
      AddMonoidHom.comp_apply,← hc,← AddMonoidHom.comp_apply,brauerPullback_section _ _ ha]
    rfl
  refine ⟨brauerPullback s b,generic_fibre_injective p sq ?_⟩
  rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,sq.w,brauerPullback_comp,
    AddMonoidHom.comp_apply,← hc]
  exact congrArg (brauerPullback a) e

open Family ZeroCycle
open scoped Polynomial
attribute [local instance] Polynomial.algebra

omit [CharZero k] [IsIntegral X] [Smooth p] in
theorem line_after_change (R : Type) [CommRing R] (i : space R ⟶ X)
    [Algebra k R] (hi : i ≫ p = toBase k R)
    {f : T ⟶ X} {q : T ⟶ line k} (sq : IsPullback q f (lineBase k) p) :
    ∃ j : space R[X] ⟶ T, IsPullback j ((spec (algebraMap R R[X]))) f i := by
  let c := parameter k R[X]
  let l := (spec (algebraMap R R[X]))
  have h : IsPullback c l (lineBase k) (i ≫ p) := by
    rw [hi]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout k R k[X] R[X])).flip
  let j := sq.lift c (l ≫ i) (h.w.trans (Category.assoc ..).symm)
  refine ⟨j,IsPullback.of_right ?_ (sq.lift_snd ..) sq⟩
  rw [show j ≫ q = c from sq.lift_fst ..]
  exact h

include p in
theorem relative_line_brauer {f : T ⟶ X} {q : T ⟶ line k}
    (sq : IsPullback q f (lineBase k) p) :
    Function.Surjective (brauerPullback f) := by
  let K := X.functionField
  let g := genericMorphism X
  letI : Algebra k K := (Spec.preimage (g ≫ p)).hom.toAlgebra
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨i,H⟩ := line_after_change p K g (Spec.map_preimage _).symm sq
  haveI : IsIntegral (space K[X]) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : Smooth f := MorphismProperty.of_isPullback sq (smooth_line k)
  let s := sq.lift (p ≫ atMap (0 : k)) (𝟙 X)
    (by rw [Category.assoc,at_base,Category.comp_id,Category.id_comp])
  exact surjective_of_generic_fibre p H s (sq.lift_snd ..)
    ((Brauer.constant_iff_surjective _).mp (affine_line_brauer K))

end
end ConjectureE.SheafLift
