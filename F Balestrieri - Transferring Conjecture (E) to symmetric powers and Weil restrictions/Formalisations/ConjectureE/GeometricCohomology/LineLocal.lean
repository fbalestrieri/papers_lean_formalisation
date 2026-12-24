import ConjectureE.GeometricCohomology.LocalExtension

/-! # Extending a class near a fibre of the affine line -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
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

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

open Family
variable {W : Scheme.{0}} {p : W ⟶ space k} {q : Y ⟶ line k} {f : Y ⟶ W}
    [IsIntegral W] [Smooth p]

/-- The open contains every point of the line over D. The class on
that part therefore agrees with its pullback by a retraction using
any section of the projection. -/
theorem line_retract (sq : IsPullback q f (lineBase k) p)
    (D : W.Opens) [Nonempty D] (s : W ⟶ Y) (hs : s ≫ f = 𝟙 W)
    (hn : 0 < n) (x : H (f ⁻¹ᵁ D) n 2)
    (i : (f ⁻¹ᵁ D : Y.Opens).toScheme ⟶ (f ⁻¹ᵁ D : Y.Opens).toScheme)
    (hi : i ≫ (f ⁻¹ᵁ D).ι = (f ⁻¹ᵁ D).ι ≫ f ≫ s) :
    rootsPullback i n 2 x = x := by
  haveI := isIntegral_of_isOpenImmersion D.ι
  have h := (isPullback_morphismRestrict f D).flip.paste_horiz sq
  obtain ⟨z, rfl⟩ := relative_line_roots h hn x
  have e : i ≫ f ∣_ D = f ∣_ D := by
    rw [← cancel_mono D.ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, hi, Category.assoc, Category.assoc, hs, Category.comp_id]
  rw [← AddMonoidHom.comp_apply, ← rootsPullback_comp, e]

/-- Let the given open include the whole line over a nonempty open
of the base. Extension holds near any fibre that a section can meet
inside the given open. -/
theorem line_local (sq : IsPullback q f (lineBase k) p)
    (j : X ⟶ Y) [IsOpenImmersion j] (D : W.Opens) [Nonempty D]
    (hd : ∀ y : Y, f y ∈ D → y ∈ Set.range j)
    (s : W ⟶ Y) (hs : s ≫ f = 𝟙 W) (hn : 0 < n) (x : H X n 2)
    (t : Y) (ht : s (f t) ∈ Set.range j) : LocalExtension j hn x t := by
  let T := (f ≫ s) ⁻¹ᵁ j.opensRange
  let S := f ⁻¹ᵁ D
  have hb : Set.range S.ι ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact hd z.val z.property
  have hh : Set.range (S.ι ≫ f ≫ s) ⊆ Set.range S.ι := by
    rw [S.range_ι]
    rintro _ ⟨z, rfl⟩
    change f (s (f z.val)) ∈ D
    rw [← Scheme.Hom.comp_apply, hs]
    exact z.property
  have hw : Set.range S.ι ⊆ Set.range T.ι := by
    rw [T.range_ι]
    rintro _ ⟨z, rfl⟩
    exact hb (hh ⟨z, rfl⟩)
  have hc : Set.range (T.ι ≫ f ≫ s) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  let b := IsOpenImmersion.lift j _ hb
  let w := IsOpenImmersion.lift T.ι _ hw
  let c := IsOpenImmersion.lift j _ hc
  let i := IsOpenImmersion.lift S.ι _ hh
  have eb : b ≫ j = S.ι := IsOpenImmersion.lift_fac ..
  have ew : w ≫ T.ι = S.ι := IsOpenImmersion.lift_fac ..
  have ec : c ≫ j = T.ι ≫ f ≫ s := IsOpenImmersion.lift_fac ..
  have ei : i ≫ S.ι = S.ι ≫ f ≫ s := IsOpenImmersion.lift_fac ..
  haveI : IsOpenImmersion (b ≫ j) := by rw [eb]; infer_instance
  have e : w ≫ c = i ≫ b := by
    rw [← cancel_mono j, Category.assoc, ec, ← Category.assoc, ew, Category.assoc, eb, ei]
  obtain ⟨z⟩ := ‹Nonempty D›
  have hz : s z.val ∈ S := by
    change f (s z.val) ∈ D
    rw [← Scheme.Hom.comp_apply, hs]
    exact z.property
  refine ⟨T, S, T.ι, b, w, rootsPullback c n 2 x, inferInstance, IsOpenImmersion.of_comp b j,
    ⟨⟨_, hz⟩⟩, ⟨⟨t, ht⟩, rfl⟩, eb.trans ew.symm, ?_⟩
  rw [← AddMonoidHom.comp_apply (rootsPullback w n 2), ← rootsPullback_comp,
    e, rootsPullback_comp, AddMonoidHom.comp_apply, line_retract sq D s hs hn _ i ei]

end
end ConjectureE.SheafLift.Purity
