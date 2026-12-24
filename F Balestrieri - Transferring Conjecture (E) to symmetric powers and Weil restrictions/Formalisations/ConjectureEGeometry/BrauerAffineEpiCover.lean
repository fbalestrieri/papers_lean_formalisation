import ConjectureEGeometry.BrauerSplitSections
import Mathlib.CategoryTheory.Sites.EpiMono

/-! # Single affine coverings for local lifts of étale sheaf epimorphisms

Compactness gives finitely many affine étale charts with lifts. Their disjoint
union is affine, still covers the target, and carries the tuple of local lifts.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)

theorem etaleSieve_cover_iff (U : X.Etale) (S : Sieve U) :
    S ∈ X.smallEtaleTopology U ↔ ∀ x : U.left, ∃ (T : X.Etale) (a : T ⟶ U) (t : T.left),
      S a ∧ Etale a.left ∧ a.left t = x := by
  rw [Scheme.smallEtaleTopology, Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
  exact X.mem_toGrothendieck_smallPretopology U S

private theorem sheafEpi_affineLift_at [Epi φ] {U : X.Etale} (z : G.obj.obj (op U)) (x : U.left) :
    ∃ (T : X.Etale) (a : T ⟶ U) (t : T.left) (v : F.obj.obj (op T)),
      IsAffine T.left ∧ Etale a.left ∧ a.left t = x ∧ φ.hom.app (op T) v = G.obj.map a.op z := by
  letI : Sheaf.IsLocallySurjective φ := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).mpr inferInstance
  obtain ⟨V, c, y, ⟨l, hl⟩, hc, hy⟩ :=
    (etaleSieve_cover_iff _ _).mp (Presheaf.imageSieve_mem X.smallEtaleTopology φ.hom z) x
  obtain ⟨R, a, ha, t, ht⟩ := V.left.exists_Spec_apply_eq y
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (a ≫ V.hom) (inferInstance : Etale (a ≫ V.hom))
  let j : T ⟶ V := MorphismProperty.Over.homMk a rfl
  refine ⟨T, j ≫ c, t, F.obj.map j.op l, inferInstanceAs (IsAffine (Spec R)),
    inferInstanceAs (Etale (a ≫ c.left)), (congrArg (c.left ·) ht).trans hy, ?_⟩
  rw [NatTrans.naturality_apply φ.hom, hl, op_comp, G.obj.map_comp]
  rfl

/-- An epimorphism of abelian étale sheaves lifts each given section over one
affine surjective étale covering of any quasi-compact test scheme. -/
theorem sheafEpi_singleAffineCover [Epi φ] {U : X.Etale} [CompactSpace U.left]
    (z : G.obj.obj (op U)) :
    ∃ (V : X.Etale) (a : V ⟶ U) (v : F.obj.obj (op V)),
      IsAffine V.left ∧ Etale a.left ∧ Surjective a.left ∧ φ.hom.app (op V) v = G.obj.map a.op z := by
  classical
  choose T a t l aff et hit lift using sheafEpi_affineLift_at φ z
  let ranges (x : U.left) := Set.range (a x).left
  have covers : Set.univ ⊆ ⋃ x, ranges x := fun x _ => Set.mem_iUnion.mpr ⟨x, t x, hit x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover ranges
    (fun x => (a x).left.isOpenMap.isOpen_range) covers
  let T' (i : s) := (T i).left
  let a' (i : s) : T' i ⟶ U.left := (a i).left
  haveI (i : s) : IsAffine (T' i) := aff i
  let d := Sigma.desc a'
  haveI : Etale d := IsZariskiLocalAtSource.sigmaDesc (fun i => et (i : U.left))
  haveI : Surjective d := Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall (fun x => by
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, h⟩))
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (d ≫ U.hom) (inferInstance : Etale (d ≫ U.hom))
  let j (i : s) : T i ⟶ V := MorphismProperty.Over.homMk (Sigma.ι T' i) (by
    change Sigma.ι T' i ≫ Sigma.desc a' ≫ U.hom = _
    rw [Sigma.ι_desc_assoc]; exact MorphismProperty.Over.w (a i))
  let c : V ⟶ U := MorphismProperty.Over.homMk d rfl
  have hj (i : s) : j i ≫ c = a i := MorphismProperty.Over.Hom.ext (Sigma.ι_desc a' i)
  have hc : IsColimit (Cofan.mk V.left (fun i => (j i).left)) := coproductIsCoproduct T'
  obtain ⟨v, hv⟩ := (etaleSections_bijective j hc F).surjective (fun i => l (i : U.left))
  refine ⟨V,c,v,inferInstanceAs (IsAffine (∐ T')),inferInstanceAs (Etale d),inferInstanceAs (Surjective d),
    (etaleSections_bijective j hc G).injective ?_⟩
  funext i
  change G.obj.map (j i).op (φ.hom.app (op V) v) = G.obj.map (j i).op (G.obj.map c.op z)
  rw [← NatTrans.naturality_apply φ.hom, show F.obj.map (j i).op v = _ from congrFun hv i, lift]
  rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp, hj]

end
end ConjectureEGeometry.EtaleBrauer
