import ConjectureEGeometry.BrauerFiniteFlatNorm

/-! # Cartesian base change of the global norm

To compare two sections on an arbitrary étale test, restrict near a point
to finite-free affine charts on both sides, refine the cartesian square,
and use determinant base change. The equality on germs descends to an
equality of sections on the entire test scheme.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    {U : Y.Etale} {W : Y'.Etale} (a : W.left ⟶ U.left) (b : pullback W.hom f' ⟶ pullback U.hom f)
    (cart : IsPullback (pullback.fst W.hom f') b a (pullback.fst U.hom f))

include cart in
private theorem refineSquare {T : Y.Etale} {S : Y'.Etale} (α : S ⟶ W) (β : T ⟶ U)
    (h : S.left ⟶ T.left) (over : h ≫ β.left = α.left ≫ a) :
    ∃ b' : pullback S.hom f' ⟶ pullback T.hom f,
      IsPullback (pullback.fst S.hom f') b' h (pullback.fst T.hom f) ∧
      b' ≫ ((etaleBaseChange f).map β).left = ((etaleBaseChange f').map α).left ≫ b := by
  have big := (etaleBaseChange_square f' α).flip.paste_horiz cart.flip
  rw [← over] at big
  let right := (etaleBaseChange_square f β).flip
  exact ⟨_, (big.of_right' right).flip, right.lift_fst ..⟩

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']

private theorem refineCharts (x : W.left) : ∃ (T : Y.Etale) (S : Y'.Etale) (α : S ⟶ W) (β : T ⟶ U) (h : S.left ⟶ T.left) (s : S.left),
    freeChart f T ∧ freeChart f' S ∧ IsOpenImmersion α.left ∧ α.left s = x ∧ h ≫ β.left = α.left ≫ a := by
  obtain ⟨T, β, y, hT, hβ, hy⟩ := freeChart_neighborhood f U (a x)
  let O := a ⁻¹ᵁ β.left.opensRange
  have hx : x ∈ O := ⟨y, hy⟩
  let V : Y'.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ W.hom) inferInstance
  let c : V ⟶ W := MorphismProperty.Over.homMk O.ι rfl
  obtain ⟨S, d, z, hS, hd, hz⟩ := freeChart_neighborhood f' V ⟨x, hx⟩
  let α := d ≫ c
  have img : Set.range (α.left ≫ a) ⊆ Set.range β.left := by
    rintro _ ⟨w, rfl⟩
    exact (d.left w).property
  exact ⟨T, S, α, β, IsOpenImmersion.lift β.left (α.left ≫ a) img, z, hT, hS,
    inferInstanceAs (IsOpenImmersion (d.left ≫ O.ι)), congrArg (O.ι ·) hz, IsOpenImmersion.lift_fac ..⟩

include cart in
/-- The determinant norm on the entire small étale sheaf commutes with
every cartesian change of test scheme, without any affineness assumption. -/
theorem normSection_cartesian (x : Γ(pullback U.hom f, ⊤)ˣ) :
    normSection f' W (Units.map b.appTop.hom.toMonoidHom x) =
      Units.map a.appTop.hom.toMonoidHom (normSection f U x) := by
  apply Units.ext
  apply TopCat.Presheaf.section_ext W.left.sheaf ⊤
  intro w _
  obtain ⟨T, S, α, β, h, z, hT, hS, hα, hz, over⟩ := refineCharts f f' a w
  obtain ⟨b', hs, hb⟩ := refineSquare f f' a b cart α β h over
  have onChart := normSection_baseChange f f' T S hT hS h b' hs
    (Units.map ((etaleBaseChange f).map β).left.appTop.hom.toMonoidHom x)
  have hleft : Units.map b'.appTop.hom.toMonoidHom (Units.map ((etaleBaseChange f).map β).left.appTop.hom.toMonoidHom x) =
      Units.map ((etaleBaseChange f').map α).left.appTop.hom.toMonoidHom (Units.map b.appTop.hom.toMonoidHom x) := by
    change Units.map (b' ≫ ((etaleBaseChange f).map β).left).appTop.hom.toMonoidHom x =
      Units.map (((etaleBaseChange f').map α).left ≫ b).appTop.hom.toMonoidHom x
    rw [hb]
    rfl
  rw [hleft, normSection_natural f' α, normSection_natural f β] at onChart
  have hright : Units.map h.appTop.hom.toMonoidHom (Units.map β.left.appTop.hom.toMonoidHom (normSection f U x)) =
      Units.map α.left.appTop.hom.toMonoidHom (Units.map a.appTop.hom.toMonoidHom (normSection f U x)) := by
    change Units.map (h ≫ β.left).appTop.hom.toMonoidHom _ = Units.map (α.left ≫ a).appTop.hom.toMonoidHom _
    rw [over]
  rw [hright] at onChart
  subst w
  apply (ConcreteCategory.bijective_of_isIso (α.left.stalkMap z)).injective
  refine (α.left.germ_stalkMap_apply ⊤ z trivial _).trans (Eq.trans ?_ (α.left.germ_stalkMap_apply ⊤ z trivial _).symm)
  exact congrArg (fun t => S.left.presheaf.germ ⊤ z trivial t) (congrArg Units.val onChart)

end
end ConjectureEGeometry.EtaleBrauer
