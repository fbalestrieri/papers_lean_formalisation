import ConjectureE.SheafLift.VanishingFirst

/-! # Global functions on a smooth proper fibration with a section -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open CurveMap ChowFiniteOrder
variable {k : Type} [Field k] [CharZero k]

theorem over_scalars (p : X ⟶ space k) [IsProper p] [GeometricallyIntegral p]
    (e : X ⟶ X) (h : e ≫ p = p) (x : Γ(X,⊤)) : e.appTop.hom x = x := by
  obtain ⟨t,rfl⟩ := (scalar_bijective p).2 x
  change (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) ≫ e.appTop).hom t = _
  rw [Category.assoc,← Scheme.Hom.comp_appTop,h]

theorem section_bijective [IsIntegral Y] (p : Y ⟶ space k)
    (f : X ⟶ Y) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) : Function.Bijective f.appTop.hom := by
  haveI := IsSchemeTheoreticallyDominant.of_isDominant f
  refine ⟨f.app_injective ⊤,fun x => ⟨s.appTop.hom x,?_⟩⟩
  let c := IsPullback.of_hasPullback f (genericMorphism Y)
  let a := pullback.snd f (genericMorphism Y)
  let i := pullback.fst f (genericMorphism Y)
  haveI := generic_dominant Y
  haveI := IsSchemeTheoreticallyDominant.of_isDominant (genericMorphism Y)
  haveI := IsSchemeTheoreticallyDominant.of_isPullback c.flip
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom (Spec.preimage (genericMorphism Y ≫ p)).hom.injective
  let l := c.lift (i ≫ f ≫ s) a (by rw [Category.assoc,Category.assoc,hs,Category.comp_id]; exact c.w)
  apply (show Function.Injective i.appTop.hom from i.app_injective ⊤)
  change ((s.appTop ≫ f.appTop) ≫ i.appTop).hom x = _
  rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,
    ← show l ≫ i = i ≫ f ≫ s from c.lift_fst ..,Scheme.Hom.comp_appTop]
  exact over_scalars a l (c.lift_snd ..) (i.appTop.hom x)

variable (p : Y ⟶ space k) [Smooth p] (f : X ⟶ Y)
    [Smooth f] [IsProper f] [GeometricallyIntegral f]

include p in
omit [IsProper f] in
theorem test_section (U : Y.Etale) (t : U.left) :
    ∃ (V : Y.Etale) (j : V ⟶ U), t ∈ Set.range j.left ∧ IsIntegral V.left ∧
      IsAffine V.left ∧ ∃ s : V.left ⟶ (changed f V).left, s ≫ projTest f V = 𝟙 _ := by
  obtain ⟨V,j,hj,hi,ha,s,hs⟩ := refine_section p (U := U) (projTest f U) t
  let c := etaleBaseChange_square f j
  exact ⟨V,j,hj,hi,ha,c.lift (𝟙 _) s ((Category.id_comp _).trans hs.symm),c.lift_fst ..⟩

include p in
theorem test_bijective (U : Y.Etale) (t : U.left) :
    ∃ (V : Y.Etale) (j : V ⟶ U), t ∈ Set.range j.left ∧
      Function.Bijective (projTest f V).appTop.hom := by
  obtain ⟨V,j,hj,_,_,s,hs⟩ := test_section p f U t
  exact ⟨V,j,hj,section_bijective (Y := V.left) (X := (changed f V).left)
    (V.hom ≫ p) (projTest f V) s hs⟩

end
end ConjectureE.SheafLift.LowDegree
