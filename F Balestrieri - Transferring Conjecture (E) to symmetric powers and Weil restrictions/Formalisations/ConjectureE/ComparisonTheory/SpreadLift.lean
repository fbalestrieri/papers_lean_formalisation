import ConjectureE.ComparisonTheory.VanishingData

/-! # Descent of equality of two classes over a geometric fibre -/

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
variable [IsAffine S] [IsLocallyNoetherian S] [IsSeparated p]
    [Flat p] [LocallyOfFiniteType p] [QuasiCompact p] {z : global (two (μ X n))}

omit [IsSeparated p] [Flat p] [QuasiCompact p] in
theorem vertex_model (h : IsPullback i q p η) [IsAffine U.left] [Surjective U.hom]
    (u : Sec (one (μ X n)) U) (hu : atTest (last (μ X n)) _ u = onTest z U)
    (he : Lifts (μ Y n) ((rootsGlobal n i).second z)) :
    ∃ (F : Stage η) (V : (pullback p F.down).Etale) (_ : IsAffine V.left)
      (_ : Surjective V.hom) (D : Y.Etale) (a : Link (lower p F) V U)
      (b : Link (liftPoint h F) D V) (_ : b.Cartesian)
      (m : global (one (μ Y n))) (y : Sec (mid (μ Y n)) D),
      atTest (step (μ Y n)) _ y = ((chain a b (liftPoint_fst h F)).on n).first u - onTest m D := by
  haveI : IsAffineHom η := isAffineHom_of_isAffine _
  haveI : IsAffineHom i := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  obtain ⟨D,hD,l,hl,m,y,hy⟩ := primitive u hu he
  let c := canonical i U
  obtain ⟨F,V,hV,r,hr,b,hb,hrel⟩ := model h c (canonical_cart ..) l
  let a := (canonical (lower p F) U).pre r
  have e : chain a b (liftPoint_fst h F) = c.pre l := by
    apply link_ext
    change b.map ≫ r.left ≫ projTest (lower p F) U = l.left ≫ c.map
    rw [← Category.assoc,show b.map ≫ r.left = _ from hrel,Category.assoc,extend_map]
  haveI := change_cover (lower p F) U
  have hs : Surjective V.hom := by
    rw [← MorphismProperty.Over.w r]
    infer_instance
  exact ⟨F,V,hV,hs,D,a,b,hb,m,y,by rw [e]; exact hy⟩

theorem spread_lift (h : IsPullback i q p η) (hn : 0 < n)
    (he : Lifts (μ Y n) ((rootsGlobal n i).second z)) :
    ∃ (F : Stage η) (G : Stage F.pt), Lifts (μ _ n)
      ((rootsGlobal n (lower (pullback.snd p F.down) G ≫ lower p F)).second z) := by
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨U,hU,hs,u,hu⟩ := vertex_data z
  haveI := affine_pairs p U
  obtain ⟨R,hR,s,t,hr,v,hv⟩ := edge_data u hu
  obtain ⟨F,V,hV,hv₀,D,a,b,hb,m,y,hy⟩ := vertex_model h u hu he
  haveI : IsAffineHom F.down := isAffineHom_of_isAffine _
  haveI : IsAffineHom (lower p F) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback p F.down).flip inferInstance
  haveI := affine_pairs (pullback.snd p F.down) V
  obtain ⟨W,hW,f,g,hfg,r,hf,hg⟩ := a.refine_edges s t
  exact ⟨F,spread_edges (liftPoint_cart h F) hb hf hg (liftPoint_fst h F) u hu v hv hn y hy⟩

end
end ConjectureE.SheafLift.Spread
