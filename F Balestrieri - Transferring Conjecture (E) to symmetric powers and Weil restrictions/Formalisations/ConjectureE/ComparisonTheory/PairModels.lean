import ConjectureE.ComparisonTheory.EdgeModels

/-! # Spreading a pair cover and its endpoint maps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

local notation "μ" => KummerSequence.rootsOfUnity
variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

open Link
variable {a : Link i D U} {f g : D₁ ⟶ D}

theorem pair_surj (U : X.Etale) (i : Y ⟶ X) (r : D ⟶ changed i (pairs U))
    [Surjective r.left] : Surjective (pair (r ≫ changeMap i (left U)) (r ≫ changeMap i (right U))).left := by
  haveI : Surjective (pair (left U) (right U)).left := by
    have e : pair (left U) (right U) = 𝟙 _ := by
      simpa only [Category.id_comp] using pair_eta (𝟙 (pairs U))
    rw [e]
    exact inferInstanceAs (Surjective (𝟙 (pairs U).left))
  haveI := change_pair i (left U) (right U)
  rw [show pair (r ≫ changeMap i (left U)) (r ≫ changeMap i (right U)) =
      r ≫ pair (changeMap i (left U)) (changeMap i (right U)) from
    pair_ext (by rw [pair_left,Category.assoc,pair_left])
      (by rw [pair_right,Category.assoc,pair_right])]
  exact inferInstanceAs (Surjective (r.left ≫
    (pair (changeMap i (left U)) (changeMap i (right U))).left))

theorem of_vertices [IsAffine S] [IsLocallyNoetherian S] [IsSeparated p]
    [Flat p] [LocallyOfFiniteType p] [IsAffine U.left] [IsAffine D.left]
    [Surjective U.hom] [Surjective D.hom] (h : IsPullback i q p η)
    (ha : a.Cartesian) (hn : 0 < n) (z : global (two (μ Y n)))
    (y : Sec (one (μ Y n)) D) (hy : atTest (last (μ Y n)) _ y = onTest z D) :
    HasModel h (cohom _ z) := by
  haveI : IsSeparated q := MorphismProperty.of_isPullback h inferInstance
  haveI := affine_pairs p U
  haveI := affine_pairs q D
  obtain ⟨R,hR,f,g,hfg,v,hv⟩ := edge_data y hy
  obtain ⟨F,V,hV,r,hr,b,hb,e⟩ := model h a.pairsOver (pairs_cart ha) (pair f g)
  have hl := e.comp (a.pairs_left.extend h F)
  have hm := e.comp (a.pairs_right.extend h F)
  rw [pair_left] at hl
  rw [pair_right] at hm
  haveI : IsAffineHom F.down := isAffineHom_of_isAffine _
  haveI : IsAffineHom (lower p F) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback p F.down).flip inferInstance
  haveI := (canonical (lower p F) U).affine (canonical_cart ..)
  haveI := change_cover (lower p F) U
  haveI := pair_surj U (lower p F) r
  exact HasModel.trans F (of_edges (liftPoint_cart h F) (extend_cart ha h F) hb hl hm hn z y hy v hv)

end
end ConjectureE.SheafLift.Spread
