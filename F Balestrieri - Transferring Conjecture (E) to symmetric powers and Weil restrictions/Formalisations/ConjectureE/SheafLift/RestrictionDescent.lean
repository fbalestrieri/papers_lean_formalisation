import ConjectureE.SheafLift.RestrictionLifts

/-! # Descent of vanishing along restriction to an open subscheme -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Restriction
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U T V W : X.Etale}
    {A : Ab X} {B : Ab U.left} (u : (etaleInverseImage U.hom).obj A ⟶ B)

open Support
variable {u} [Mono U.hom]
    {z : Sec (two A) U} {w : global (one B)}

theorem Correspond.lifts (h : Correspond u z w) (hu : Compatible u) : Lifts A z := by
  classical
  choose S i hi y b hy hb using h.near
  have hc : Covers i := fun t => ⟨t,hi t⟩
  choose d hd hg using fun (V : X.Etale) => on_overlap (T := V) i hu y b hy hb
  let s (V : X.Etale) (a : Tags S V) : Sec (mid A) V :=
    d V a (Classical.choice (show Nonempty (Tags S V) from ⟨a⟩))
  have hs (V : X.Etale) (a c : Tags S V) :
      atTest (step A) V (s V a - s V c) = entry y a - entry y c := by
    rw [map_sub]
    unfold s
    rw [hd,hd,sub_sub_sub_cancel_right]
  have gs (V : X.Etale) (a c : Tags S V) :
      (compare u (hasTag i a)).zero (s V a - s V c) = image i b a - image i b c := by
    unfold s
    rw [map_sub,hg,hg,sub_sub_sub_cancel_right]
  haveI := injective_underlying (mid A)
  obtain ⟨t,ht⟩ := adjust_family S (I := (mid A).obj) s
  let v := fun l => y l - atTest (step A) _ (t l)
  obtain ⟨x,hx⟩ := glue_cover i hc v (by
    intro V l m a c _
    let r : Tags S V := ⟨l,a⟩
    let q : Tags S V := ⟨m,c⟩
    have e : res (mid A) a (t l) - res (mid A) c (t m) = s V r - s V q := by
      apply ht V r q
      intro W f
      change _ = res (mid A) f (s V r - s V q)
      apply hu.unique (hasTag i (pullTag f r))
      · rw [hs,natural,hs,map_sub]
        unfold entry
        rw [res_comp,res_comp]
      · rw [gs,(square u _ (hasTag i r) f).zero,gs,map_sub,image_res,image_res]
    have he := hs V r q
    rw [← e,map_sub] at he
    unfold v
    rw [map_sub,map_sub,← natural,← natural]
    change entry y r - _ = entry y q - _
    linear_combination (norm := abel) -he)
  refine ⟨x,eq_cover i hc fun l => ?_⟩
  rw [← natural,hx]
  unfold v
  rw [map_sub,last_zero,sub_zero,hy]

attribute [local instance] inverse_additive inverse_left

omit [Mono U.hom] in
theorem compatible_units (U : X.Etale) :
    Compatible (U := U) (inverseImageUnits U.hom) := by
  intro T h
  have he (v : Γ(T.left,⊤)ˣ) :
      (compare (inverseImageUnits U.hom) h).coeff (unitSection X T v) =
        unitSection U.left (localTest h) v := by
    refine (pull_units (U := T) (V := localTest h) U.hom (𝟙 T.left)
      ((Category.id_comp _).trans (localTest_comp h).symm) v).trans ?_
    apply congrArg (unitSection U.left (localTest h))
    apply Units.ext
    change (Scheme.Hom.appTop (𝟙 T.left)).hom (v : Γ(T.left,⊤)) = (v : Γ(T.left,⊤))
    simp
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := unit_image T x
    obtain ⟨b,rfl⟩ := unit_image T y
    rw [he,he] at e
    exact congrArg (unitSection X T)
      ((show Function.Injective (unitSection U.left (localTest h)) from
        (sectionsUnits _).injective) e)
  intro x
  obtain ⟨a,rfl⟩ := unit_image (localTest h) x
  exact ⟨_,he a⟩

theorem lift_of_pull_zero (U : X.Etale) [Mono U.hom]
    (a : integers X ⟶ two (multiplicativeGroup X))
    (h : cohomologicalPullback U.hom 2 (classOf.{0} a) = 0) :
    Lifts (multiplicativeGroup X) (value a U) := by
  rw [pull_class,← cohom_value,cohom_vanish] at h
  obtain ⟨v,hv⟩ := h
  apply Correspond.lifts (w := v) _ (compatible_units U)
  intro T j
  rw [res_value,onTest,natural]
  erw [hv,res_value]
  exact pull_value (U := T) (V := localTest (show Nonempty (T ⟶ U) from ⟨j⟩))
    U.hom _ a (𝟙 T.left) ((Category.id_comp _).trans (localTest_comp (show Nonempty (T ⟶ U) from ⟨j⟩)).symm)

end
end ConjectureE.SheafLift.Restriction
