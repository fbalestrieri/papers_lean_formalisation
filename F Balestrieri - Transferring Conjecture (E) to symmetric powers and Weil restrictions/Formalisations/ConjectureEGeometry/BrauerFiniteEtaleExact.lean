import ConjectureEGeometry.BrauerDirectImageCriterion
import ConjectureEGeometry.BrauerEtaleSheets
import ConjectureEGeometry.BrauerSplitSections
import Mathlib.CategoryTheory.Sites.EpiMono

/-! # Exact direct image for finite étale morphisms

An epimorphism of abelian étale sheaves lifts sections locally. Split a
finite étale cover around a given point and choose lifts on its sheets.
A common refinement permits simultaneous gluing, proving local lifting
for the direct image. The étale adjunction supplies left exactness.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)

private theorem cover_iff {S : Scheme.{u}} (U : S.Etale) (R : Sieve U) :
    R ∈ S.smallEtaleTopology U ↔ ∀ u : U.left, ∃ (T : S.Etale) (a : T ⟶ U) (t : T.left),
      R a ∧ Etale a.left ∧ a.left t = u := by
  rw [Scheme.smallEtaleTopology, Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
  exact S.mem_toGrothendieck_smallPretopology U R

private theorem sheafEpi_lifts [Epi φ] {U : X.Etale} (z : G.obj.obj (op U)) (x : U.left) :
  ∃ (T : X.Etale) (a : T ⟶ U) (t : T.left) (w : F.obj.obj (op T)),
    Etale a.left ∧ a.left t = x ∧ φ.hom.app (op T) w = G.obj.map a.op z := by
  letI : Sheaf.IsLocallySurjective φ := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).mpr inferInstance
  have h := Presheaf.imageSieve_mem X.smallEtaleTopology φ.hom z
  obtain ⟨T, a, t, ⟨w, hw⟩, ha, hx⟩ := (cover_iff _ _).mp h x
  exact ⟨T, a, t, w, ha, hx, hw⟩

variable (f : X ⟶ Y) [IsFinite f] [Etale f]
omit [IsFinite f] [Etale f] in
private theorem local_lift_split [Epi φ] {W : Y.Etale} (c : SplitEtaleChart f W)
    (z : G.obj.obj (op ((etaleBaseChange f).obj W))) (w : W.left) :
    ∃ (V : Y.Etale) (a : V ⟶ W) (v : V.left) (q : F.obj.obj (op ((etaleBaseChange f).obj V))),
      Etale a.left ∧ a.left v = w ∧ φ.hom.app _ q = G.obj.map ((etaleBaseChange f).map a).op z := by
  classical
  choose T d t l et ht hl using fun i : c.Label => sheafEpi_lifts φ (G.obj.map (c.chartMap f i).op z) w
  obtain ⟨Z, a, v, ha, hv, lifts⟩ := commonEtaleNeighborhood w (fun i => (T i).left) (fun i => (d i).left) et t ht
  choose b hb using lifts
  let V : Y.Etale := MorphismProperty.Over.mk ⊤ (a ≫ W.hom) (inferInstance : Etale (a ≫ W.hom))
  let α : V ⟶ W := MorphismProperty.Over.homMk a rfl
  let β (i : c.Label) : c.restrictedChart f α i ⟶ T i := MorphismProperty.Over.homMk (b i) (by
    change b i ≫ (T i).hom = a ≫ (c.chart f i).hom
    rw [← MorphismProperty.Over.w (d i), ← Category.assoc, hb i])
  have fac (i : c.Label) : β i ≫ d i = c.restriction f α i := MorphismProperty.Over.Hom.ext (hb i)
  obtain ⟨q, hq⟩ := (etaleSections_bijective (c.liftedMap f α) (c.lifted_isColimit f α) F).surjective (fun i => F.obj.map (β i).op (l i))
  refine ⟨V, α, v, q, ha, hv, (etaleSections_bijective (c.liftedMap f α) (c.lifted_isColimit f α) G).injective ?_⟩
  funext i
  have hqi := congrFun hq i
  change F.obj.map (c.liftedMap f α i).op q = _ at hqi
  change G.obj.map (c.liftedMap f α i).op (φ.hom.app _ q) = G.obj.map (c.liftedMap f α i).op (G.obj.map ((etaleBaseChange f).map α).op z)
  rw [← NatTrans.naturality_apply φ.hom, hqi, NatTrans.naturality_apply φ.hom, hl i]
  simp only [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp]
  rw [← Category.assoc, fac, c.liftedMap_natural]

theorem finiteEtale_map_epi [Epi φ] : Epi ((etaleDirectImage f).map φ) := by
  apply (Sheaf.isLocallySurjective_iff_epi' (J := Y.smallEtaleTopology) AddCommGrpCat.{u} ((etaleDirectImage f).map φ)).mp
  constructor
  intro U z
  apply (cover_iff _ _).mpr
  intro x
  obtain ⟨W, g, w, hg, hw, ⟨c⟩⟩ := exists_splitEtaleChart f U x
  let zW := G.obj.map ((etaleBaseChange f).map g).op z
  obtain ⟨V, a, v, q, ha, hv, hq⟩ := local_lift_split φ f c zW w
  refine ⟨V, a ≫ g, v, ⟨q, ?_⟩, inferInstanceAs (Etale (a.left ≫ g.left)), (congrArg (g.left ·) hv).trans hw⟩
  change φ.hom.app _ q = G.obj.map ((etaleBaseChange f).map (a ≫ g)).op z
  rw [(etaleBaseChange f).map_comp, op_comp, G.obj.map_comp]
  exact hq

/-- Direct image along a finite étale morphism is exact on abelian sheaves.
Left exactness follows from the étale adjunction. Epimorphisms are preserved
by the local lifting argument on split finite coproducts. -/
theorem finiteEtaleDirectImage_exact : PreservesFiniteColimits (etaleDirectImage f) :=
  directImage_exact_of_preservesEpis f (fun a _ => finiteEtale_map_epi a f)

end
end ConjectureEGeometry.EtaleBrauer
