import ConjectureEGeometry.BrauerFiniteFlatNorm

/-! # Simultaneous free affine tests

Any finite collection of finite locally free morphisms becomes free on a
common family of affine Zariski neighborhoods of every étale test.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
private theorem finiteFree_pushout {R B C E : CommRingCat.{u}} {p : R ⟶ B} {q : C ⟶ E}
    {g : R ⟶ C} {h : B ⟶ E} (sq : IsPushout g p q h) (ff : finiteFree p) : finiteFree q := by
  letI : Algebra R B := p.hom.toAlgebra
  letI : Algebra R C := g.hom.toAlgebra
  letI : Algebra C E := q.hom.toAlgebra
  letI : Algebra B E := h.hom.toAlgebra
  letI : Algebra R E := (q.hom.comp g.hom).toAlgebra
  letI : IsScalarTower R C E := .of_algebraMap_eq' rfl
  letI : IsScalarTower R B E := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  letI : Algebra.IsPushout R C B E := CommRingCat.isPushout_iff_isPushout.mp sq
  letI : Module.Free R B := ff.2
  letI : Module.Finite R B := ff.1
  let e := Algebra.IsPushout.equiv R C B E
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Free.of_equiv e.toLinearEquiv⟩

private theorem freeChart_refinement {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] {V U : Y.Etale}
    (a : V ⟶ U) (good : freeChart p U) (av : IsAffine V.left) : freeChart p V := by
  haveI : IsAffine U.left := good.1
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := good.1
  haveI : IsAffine ((𝟭 Scheme).obj V.left) := av
  letI : IsFinite (pullback.fst U.hom p) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine (pullback U.hom p) := isAffine_of_isAffineHom (pullback.fst U.hom p)
  haveI : IsAffine ((etaleBaseChange p).obj U).left := isAffine_of_isAffineHom (pullback.fst U.hom p)
  exact ⟨av, finiteFree_pushout (isPushout_appTop_of_isPullback (etaleBaseChange_square p a)) good.2⟩

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    {ι : Type v} [Fintype ι] {Z : ι → Scheme.{u}} (q : ∀ i, Z i ⟶ Y)
    [∀ i, IsFinite (q i)] [∀ i, Flat (q i)] [∀ i, LocallyOfFinitePresentation (q i)]

/-- A common affine test trivializes the modules of all the finite algebras. -/
theorem simultaneousFreeChart_neighborhood (U : Y.Etale) (x : U.left) :
    ∃ (T : Y.Etale) (a : T ⟶ U) (t : T.left), (freeChart p T ∧ ∀ i, freeChart (q i) T) ∧ IsOpenImmersion a.left ∧ a.left t = x := by
  classical
  have refineSet (s : Finset ι) : ∃ (T : Y.Etale) (a : T ⟶ U) (t : T.left),
      (freeChart p T ∧ ∀ i ∈ s, freeChart (q i) T) ∧ IsOpenImmersion a.left ∧ a.left t = x := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨T, a, t, ht, ha, he⟩ := freeChart_neighborhood p U x
      exact ⟨T, a, t, ⟨ht, by simp⟩, ha, he⟩
    | insert i s _ ih =>
      obtain ⟨T, a, t, ⟨hp, hs⟩, ha, he⟩ := ih
      obtain ⟨V, c, v, hc, hv, eq⟩ := freeChart_neighborhood (q i) T t
      refine ⟨V, c ≫ a, v, ⟨freeChart_refinement p c hp hc.1, ?_⟩, inferInstanceAs (IsOpenImmersion (c.left ≫ a.left)), ?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hc
        · exact freeChart_refinement (q l) c (hs l hl) hc.1
      · exact (congrArg (a.left ·) eq).trans he
  simpa only [Finset.mem_univ, true_implies] using refineSet Finset.univ

abbrev simultaneousFreeCharts : ObjectProperty Y.Etale := fun U => freeChart p U ∧ ∀ i, freeChart (q i) U

theorem simultaneousFreeCharts_coverDense :
    (ObjectProperty.ι (simultaneousFreeCharts p q)).IsCoverDense Y.smallEtaleTopology where
  is_cover U := by
    rw [Scheme.smallEtaleTopology,Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
    apply (Y.mem_toGrothendieck_smallPretopology _ _).mpr
    intro x
    obtain ⟨T, a, t, good, ha, eq⟩ := simultaneousFreeChart_neighborhood p q U x
    let V : (simultaneousFreeCharts p q).FullSubcategory := ⟨T, good⟩
    exact ⟨T, a, t, Presieve.in_coverByImage (ObjectProperty.ι _) (Y := V) a, inferInstance, eq⟩
end
end ConjectureEGeometry.EtaleBrauer
