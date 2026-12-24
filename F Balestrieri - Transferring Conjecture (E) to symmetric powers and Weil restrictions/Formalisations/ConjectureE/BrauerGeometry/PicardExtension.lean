import ConjectureE.BrauerGeometry.PicardSpreadZero
import ConjectureE.DivisionTheory.DivisionFiniteStage
import ConjectureE.DivisionTheory.DivisionGaloisLines

/-! # Line bundles trivialised over a field extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Spread SheafLift.Spread.Link SheafLift.RootTrace
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open CategoryTheory.Abelian Opposite
attribute [local instance] inverse_additive inverse_left
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {i : Y ⟶ X}
variable {Ω : Type} [Field Ω] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω}
    {η : space Ω ⟶ S} {U : X.Etale} {D : Y.Etale} {a : Link i D U}
variable {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

open DivisionTheory.Division Hypersurface
variable {p : X ⟶ space k} {η : space Ω ⟶ space k}

theorem over_closed [IsAlgClosed k] [QuasiCompact p] (h : IsPullback i q p η)
    (x : Pic.H X) (he : cohomologicalPullback i 1 x = 0) : x = 0 := by
  obtain ⟨F,hF⟩ := spread_zero h x he
  obtain ⟨t,ht⟩ := Spread.rational F.down
  let a := pullback.lift (𝟙 X) (p ≫ t) (show 𝟙 X ≫ p = (p ≫ t) ≫ F.down by
    rw [Category.id_comp,Category.assoc,ht,Category.comp_id])
  have ha : a ≫ lower p F = 𝟙 X := pullback.lift_fst ..
  have e := congrArg (cohomologicalPullback a 1) hF
  rw [← cohomologicalPullback_comp,ha,cohomologicalPullback_id,map_zero] at e
  exact e

variable [CharZero k] [Smooth p] [IsProper p] [GeometricallyIntegral p]

theorem over_galois (b : RationalPoint p) (x : Pic.H X)
    (he : cohomologicalPullback (extensionProjection (AlgebraicClosure k) p) 1 x = 0) :
    x = 0 := by
  obtain ⟨F,hF⟩ := spread_zero
    (IsPullback.of_hasPullback p (sp (algebraMap k (AlgebraicClosure k)))) x he
  obtain ⟨E,v,hv,_⟩ := finite_stage_fibre p F
  apply finite_pic_injective (E := E) b
  rw [map_zero,← hv,cohomologicalPullback_comp,hF,map_zero]

theorem extension_zero (b : RationalPoint p) (h : IsPullback i q p η)
    (x : Pic.H X) (he : cohomologicalPullback i 1 x = 0) : x = 0 := by
  let t := (Spec.preimage η).hom
  letI : Algebra k Ω := t.toAlgebra
  let L := AlgebraicClosure Ω
  let K := AlgebraicClosure k
  let j : K →ₐ[k] L := IsAlgClosed.lift
  apply over_galois b
  haveI : IsProper (extensionStructure K p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap K)))
  apply over_closed (scalarMap_square p j)
  rw [← cohomologicalPullback_comp,scalarMap_fst]
  have e : fieldExtensionMap (K := k) L = fieldExtensionMap (K := Ω) L ≫ η := by
    have e₁ : fieldExtensionMap (K := k) Ω = η := Spec.map_preimage _
    rw [← e₁]
    change sp (algebraMap k L) = sp (algebraMap Ω L) ≫ sp (algebraMap k Ω)
    rw [sp_comp,← IsScalarTower.algebraMap_eq]
  let a := h.lift (extensionProjection L p) (extensionStructure L p ≫ fieldExtensionMap (K := Ω) L)
    (by rw [Category.assoc,← e]; exact pullback.condition)
  have ha : a ≫ i = extensionProjection L p := h.lift_fst ..
  rw [← ha,cohomologicalPullback_comp,he,map_zero]

end
end ConjectureE.BrauerGeometry.Picard
