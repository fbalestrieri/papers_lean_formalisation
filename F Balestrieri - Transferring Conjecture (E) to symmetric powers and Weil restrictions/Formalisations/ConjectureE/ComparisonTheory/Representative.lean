import ConjectureE.ComparisonTheory.PairModels

/-! # Descent of every geometric Kummer class to a finite-type model -/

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

/-- Every degree-two class on the geometric fibre comes from a
finite-type integral base equipped with the given geometric point.
There is no assumption of properness or smoothness. -/
theorem representative [IsAffine S] [IsLocallyNoetherian S] [IsSeparated p]
    [Flat p] [LocallyOfFiniteType p] [QuasiCompact p] (h : IsPullback i q p η)
    (hn : 0 < n) (x : Sheaf.H.{0} (μ Y n) 2) :
    ∃ (F : Stage η) (z : Sheaf.H.{0} (μ (pullback p F.down) n) 2),
      rootsPullback (liftPoint h F) n 2 z = x := by
  obtain ⟨z,rfl⟩ := cohom_surjective _ x
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨U,hU,hs,_⟩ := vertex_data (0 : global (two (μ X n)))
  haveI : IsAffineHom η := isAffineHom_of_isAffine _
  haveI : IsAffineHom i := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  let c := canonical i U
  haveI : IsAffine (changed i U).left := c.affine (canonical_cart ..)
  obtain ⟨D,t,y,hD,_,ht,hy⟩ := sheafEpi_singleAffineCover (last (μ Y n)) (onTest z (changed i U))
  rw [onTest_res] at hy
  obtain ⟨F,V,hV,r,hr,b,hb,_⟩ := model h c (canonical_cart ..) t
  haveI := LocallyOfFiniteType.isLocallyNoetherian F.down
  haveI := change_cover (lower p F) U
  haveI := change_cover i U
  haveI : Surjective V.hom := by
    rw [← MorphismProperty.Over.w r]
    infer_instance
  haveI : Surjective D.hom := by
    rw [← MorphismProperty.Over.w t]
    infer_instance
  exact HasModel.trans F (of_vertices (liftPoint_cart h F) hb hn z y hy)

end
end ConjectureE.SheafLift.Spread
