import ConjectureEGeometry.BrauerFiniteFlatNorm

/-! # Sections on disjoint summands of small étale test schemes

For an arbitrary sheaf of abelian groups, restriction to the summands of a
scheme-theoretic coproduct is bijective. Distinct summands meet only on the
empty scheme, whose sections are uniquely determined by the empty cover.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {A : X.Etale} {ι : Type u} {B : ι → X.Etale}
    (j : ∀ i, B i ⟶ A) (hc : IsColimit (Cofan.mk A.left (fun i => (j i).left)))

include hc in
private theorem summands_cover : Sieve.ofArrows B j ∈ X.smallEtaleTopology A := by
  let d := Sigma.desc fun i => (j i).left
  haveI : IsIso d := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mp ⟨hc⟩
  rw [Scheme.smallEtaleTopology,Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
  apply (X.mem_toGrothendieck_smallPretopology _ _).mpr
  intro x
  obtain ⟨⟨i,y⟩,h⟩ := (sigmaMk (fun i => (B i).left)).surjective (inv d x)
  rw [sigmaMk_mk] at h
  have fac : Sigma.ι (fun r => (B r).left) i ≫ d = (j i).left := Sigma.ι_desc ..
  haveI : IsOpenImmersion (j i).left := fac ▸ inferInstanceAs (IsOpenImmersion (Sigma.ι (fun r => (B r).left) i ≫ d))
  refine ⟨B i,j i,y,(Sieve.mem_ofArrows_iff ..).mpr ⟨i,𝟙 _,(Category.id_comp _).symm⟩,inferInstance,?_⟩
  change Sigma.ι (fun r => (B r).left) i y = inv d x at h
  rw [← fac,Scheme.Hom.comp_apply,h]
  exact congrArg (fun m : A.left ⟶ A.left => m x) (IsIso.inv_hom_id d)

private theorem eq_on_empty (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {Z : X.Etale}
    [IsEmpty Z.left] {M : AddCommGrpCat.{u}} (a b : M ⟶ F.obj.obj (op Z)) : a = b := by
  have empty : (⊥ : Sieve Z) ∈ X.smallEtaleTopology Z := by
    rw [Scheme.smallEtaleTopology,Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
    apply (X.mem_toGrothendieck_smallPretopology _ _).mpr
    exact fun z => isEmptyElim z
  exact F.property.hom_ext ⟨_,empty⟩ a b (fun I => I.hf.elim)

include hc in
/-- Arbitrary sections on the distinct summands agree on every common refinement. -/
theorem etaleSummands_compatible (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {M : AddCommGrpCat.{u}}
    (s : ∀ i, M ⟶ F.obj.obj (op (B i))) {Z : X.Etale} {i l : ι} (a : Z ⟶ B i) (b : Z ⟶ B l)
    (h : a ≫ j i = b ≫ j l) : s i ≫ F.obj.map a.op = s l ≫ F.obj.map b.op := by
  let d := Sigma.desc fun i => (j i).left
  haveI : IsIso d := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mp ⟨hc⟩
  have eq : a.left ≫ Sigma.ι (fun r => (B r).left) i = b.left ≫ Sigma.ι (fun r => (B r).left) l := by
    apply (cancel_mono d).mp
    rw [Category.assoc,Category.assoc,show Sigma.ι (fun r => (B r).left) i ≫ d = _ from Sigma.ι_desc ..,
      show Sigma.ι (fun r => (B r).left) l ≫ d = _ from Sigma.ι_desc ..]
    exact congrArg (fun m : Z ⟶ A => m.left) h
  by_cases same : i = l
  · subst l
    rw [show a = b from MorphismProperty.Over.Hom.ext ((cancel_mono (Sigma.ι (fun r => (B r).left) i)).mp eq)]
  · haveI : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne ⟨eq⟩ same
    exact eq_on_empty F _ _

include hc in
/-- Restriction is an equivalence even with arbitrary abelian test groups M. -/
theorem etaleSummands_unique (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {M : AddCommGrpCat.{u}}
    (s : ∀ i, M ⟶ F.obj.obj (op (B i))) :
    ∃! a : M ⟶ F.obj.obj (op A), ∀ i, a ≫ F.obj.map (j i).op = s i :=
  F.property.existsUnique_amalgamation_ofArrows j (summands_cover j hc) s (fun {_ _ _} a b h => etaleSummands_compatible j hc F s a b h)

private abbrev freeOne := AddCommGrpCat.of (FreeAbelianGroup PUnit.{u+1})
private abbrev generator : freeOne := FreeAbelianGroup.of PUnit.unit
private def sectionHom {M : AddCommGrpCat.{u}} (s : M) : freeOne ⟶ M :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun _ => s)
private theorem sectionHom_generator {M : AddCommGrpCat.{u}} (s : M) : sectionHom s generator = s :=
  FreeAbelianGroup.lift_apply_of ..

include hc in
/-- An abelian sheaf on the small étale site takes a disjoint union to a product of sections. -/
theorem etaleSections_bijective (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (fun z : F.obj.obj (op A) => fun i => F.obj.map (j i).op z) := by
  constructor
  · intro a b h
    have H : sectionHom a = sectionHom b := by
      apply F.property.hom_ext_ofArrows j (summands_cover j hc)
      intro i
      apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift_ext
      intro e
      cases e
      change F.obj.map (j i).op (sectionHom a generator) = F.obj.map (j i).op (sectionHom b generator)
      rw [sectionHom_generator,sectionHom_generator]; exact congrFun h i
    exact (sectionHom_generator a).symm.trans ((congrArg (fun m : freeOne ⟶ F.obj.obj (op A) => m generator) H).trans (sectionHom_generator b))
  · intro s
    obtain ⟨a,ha,_⟩ := etaleSummands_unique j hc F (fun i => sectionHom (s i))
    exact ⟨a generator,funext (fun i => (congrArg (fun m : freeOne ⟶ F.obj.obj (op (B i)) => m generator) (ha i)).trans (sectionHom_generator _))⟩

end
end ConjectureEGeometry.EtaleBrauer
