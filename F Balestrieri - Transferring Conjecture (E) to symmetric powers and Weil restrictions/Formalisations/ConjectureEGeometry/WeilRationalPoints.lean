import ConjectureEGeometry.WeilIteratedBaseChange

/-! # A rational point through scalar extension and proper evaluation -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.WeilEvaluation
open ZeroCycles ZeroCycles.Localization PrincipalBaseChange
noncomputable section
universe u

variable {k : Type u} [Field k] (F : Type u) [Field F] [Algebra k F]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X) (hs : s ≫ p = 𝟙 _)

/-- The base-changed section of the structure morphism. -/
def scalarPoint : Spec (.of F) ⟶ scalarExtension F p :=
  pullback.lift (fieldExtensionMap F ≫ s) (𝟙 _) (by simp [hs])

@[reassoc] theorem scalarPoint_structure : scalarPoint F p s hs ≫ extensionStructure F p = 𝟙 _ := pullback.lift_snd ..
@[reassoc] theorem scalarPoint_projection : scalarPoint F p s hs ≫ extensionProjection F p =
    fieldExtensionMap F ≫ s := pullback.lift_fst ..

theorem scalarPoint_square : IsPullback (scalarPoint F p s hs) (fieldExtensionMap F)
    (extensionProjection F p) s := by
  apply IsPullback.of_right (h₁₂ := extensionStructure F p) (h₂₂ := p) _ (scalarPoint_projection F p s hs)
    (IsPullback.of_hasPullback p (fieldExtensionMap F)).flip
  rw [scalarPoint_structure, hs]
  apply IsPullback.of_horiz_isIso
  exact ⟨by simp⟩

open Classical in
private theorem coeff_gen {Z : Scheme.{u}} (a x : ClosedPoint Z) :
    FreeAbelianGroup.coeff x (point a) = if a.val = x.val then (1:ℤ) else 0 := by
  classical
  simp [FreeAbelianGroup.coeff, point, Finsupp.single_apply, Subtype.ext_iff]

variable [LocallyOfFiniteType p] [CharZero k]

/-- Pullback of a rational point as a formal cycle has multiplicity one at
the single rational point obtained by base change. -/
theorem localize_rational :
    localize F p (point (rationalClosedPoint p s hs)) =
    point (rationalClosedPoint (extensionStructure F p) (scalarPoint F p s hs) (scalarPoint_structure F p s hs)) := by
  classical
  let x := rationalClosedPoint p s hs
  let u := rationalClosedPoint (extensionStructure F p) (scalarPoint F p s hs) (scalarPoint_structure F p s hs)
  have ux : extensionProjection F p u.val = x.val := by
    change (scalarPoint F p s hs ≫ extensionProjection F p) _ = _
    rw [scalarPoint_projection]
    apply congrArg s (Subsingleton.elim _ _)
  have unique (y : ClosedPoint (scalarExtension F p)) (hy : extensionProjection F p y.val = x.val) : u.val = y.val := by
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (scalarPoint_square F p s hs) y.val
      (IsLocalRing.closedPoint k) hy
    exact (congrArg (scalarPoint F p s hs) (Subsingleton.elim _ z)).trans hz
  change localize F p (point x) = point u
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  change FreeAbelianGroup.coeff y (localize F p (point x)) = FreeAbelianGroup.coeff y (point u)
  rw [coeff_gen]
  by_cases hy : extensionProjection F p y.val = x.val
  · rw [coeff_localize F p y x hy, coeff_gen]
    simp [unique y hy]
  · have ne : u.val ≠ y.val := fun h => hy ((congrArg (extensionProjection F p) h).symm.trans ux)
    rw [if_neg ne]
    by_cases closed : IsClosed {extensionProjection F p y.val}
    · let v : ClosedPoint X := ⟨_, closed⟩
      rw [coeff_localize F p y v rfl, coeff_gen, if_neg]
      exact fun h => hy h.symm
    · exact coeff_localize_nonclosed F p y closed _

omit [CharZero k] in
theorem push_rational (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (e : X ⟶ Y) [IsProper e] (he : e ≫ q = p) :
    pushforward e (point (rationalClosedPoint p s hs)) =
      point (rationalClosedPoint q (s ≫ e) (by rwa [Category.assoc, he])) := by
  let x := rationalClosedPoint p s hs
  let y := rationalClosedPoint q (s ≫ e) (by rwa [Category.assoc, he])
  change pushforward e (point x) = point y
  have im : imagePoint e x = y := rfl
  have xdeg : (pointDegree p x : ℤ) = 1 := (degree_point p x).symm.trans (rationalPoint_degree p s hs)
  have ydeg : (pointDegree q y : ℤ) = 1 := (degree_point q y).symm.trans (rationalPoint_degree q _ _)
  have eq : pointDegree (e ≫ q) x = pointDegree p x := by congr 1
  have one : multiplicity e x = 1 := by
    have d := pointDegree_comp e q x
    rw [eq, im] at d
    have dx : pointDegree p x = 1 := by exact_mod_cast xdeg
    have dy : pointDegree q y = 1 := by exact_mod_cast ydeg
    simpa [dx,dy] using d.symm
  rw [pushforward_point, im, one, one_smul]

end
end ConjectureEGeometry.WeilEvaluation
