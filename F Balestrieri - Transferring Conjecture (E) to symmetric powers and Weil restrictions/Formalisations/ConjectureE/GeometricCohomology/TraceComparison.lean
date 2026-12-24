import ConjectureE.GeometricCohomology.ResidualTrace
import ConjectureE.SheafLift.KummerBaseChange

/-! # Comparing traces on a dense open with the residual contribution -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity

open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k] [CharZero k]

variable {P R W U V O : Scheme.{0}} {f : X ⟶ Y} {i : U ⟶ Y}
    {s : S ⟶ X} {a : S ⟶ U} {p : P ⟶ W} {g : P ⟶ X} {w : W ⟶ Y}

/-- Compare pullbacks of the same morphism on a further test scheme. -/
theorem across (sq : IsPullback s a f i) (sq' : IsPullback g p f w)
    (q : V ⟶ W) (h : V ⟶ U) (e : h ≫ i = q ≫ w) :
    ∃ m : pullback q p ⟶ S, IsPullback m (pullback.fst _ _) a h ∧
      m ≫ s = pullback.snd _ _ ≫ g := by
  have H := (IsPullback.of_hasPullback q p).flip.paste_horiz sq'
  rw [← e] at H
  let m := sq.lift _ (pullback.fst q p ≫ h) (H.w.trans (Category.assoc ..).symm)
  have hm : m ≫ s = pullback.snd _ _ ≫ g := sq.lift_fst ..
  exact ⟨m, IsPullback.of_right (by rw [hm]; exact H) (sq.lift_snd ..) sq, hm⟩

variable [IsFinite a] [Flat a] [LocallyOfFinitePresentation a]
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (u : W ⟶ P) [IsOpenImmersion u] (v : R ⟶ P) [IsOpenImmersion v] [IsFinite (v ≫ p)]

/-- Compute the contribution of the section over the smaller open V.
The residual contribution can be computed already on T. -/
theorem compare_trace (sq : IsPullback s a f i) (sq' : IsPullback g p f w)
    (hu : u ≫ p = 𝟙 W) (hc : IsCompl u.opensRange v.opensRange)
    (j : O ⟶ X) [Mono j] (b : S ⟶ O) (hb : b ≫ j = s)
    (l : T ⟶ W) (q : V ⟶ T) (h : V ⟶ U) (e : h ≫ i = (q ≫ l) ≫ w)
    (d : V ⟶ O) (hd : d ≫ j = (q ≫ l) ≫ u ≫ g)
    (c : pullback l (v ≫ p) ⟶ O) (he : c ≫ j = pullback.snd _ _ ≫ v ≫ g)
    (x : H O n r) :
    rootsPullback h n r (tr a n r (rootsPullback b n r x)) =
      rootsPullback d n r x +
        rootsPullback q n r (tr (pullback.fst l (v ≫ p)) n r (rootsPullback c n r x)) := by
  obtain ⟨m, hm, em⟩ := across sq sq' (q ≫ l) h e
  have sq₀ : IsPullback (𝟙 R) (v ≫ p) (v ≫ p) (𝟙 W) := by
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨m', hm', em'⟩ := across (IsPullback.of_hasPullback l (v ≫ p)).flip sq₀
    (q ≫ l) q (Category.comp_id _).symm
  have eqd : sectionMap p u (q ≫ l) hu ≫ m ≫ b = d := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hb, em, hd, sectionMap,
      pullback.lift_snd_assoc, Category.assoc]
  have eqc : residualMap p v (q ≫ l) ≫ m ≫ b = m' ≫ c := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hb, em, Category.assoc, he,
      residualMap, pullback.lift_snd_assoc, ← Category.assoc m', em', Category.comp_id,
      Category.assoc]
  rw [base_change hm, trace_section _ u v _ hu hc, base_change hm']
  simp only [← AddMonoidHom.comp_apply (rootsPullback _ _ _) (rootsPullback _ _ _),
    ← rootsPullback_comp, eqd, eqc]

end
end ConjectureE.SheafLift.Purity
