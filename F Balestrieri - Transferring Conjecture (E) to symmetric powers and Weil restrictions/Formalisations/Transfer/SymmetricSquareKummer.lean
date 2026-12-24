import Transfer.WeilKummerPair
import ConjectureE.ComparisonTheory.EnlargeProjective
import ConjectureE.BrauerGeometry.TraceStableExtension

/-! # The self-product used to handle curves in Lemma 3.3

The low-degree product decomposition also applies to the two copies of
the geometric fibre of X. In degree one it preserves vanishing.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.SymmetricTrace
open SheafLift SheafLift.RootTrace Infinitesimal BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k}

theorem square_variety (hp : Variety p) : Variety (pullback.fst p p ≫ p) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  exact ⟨inferInstance,ComparisonTheory.Enlarge.projective p p hp.projective hp.projective,
    geometricallyIntegral_comp_of_smooth _ _⟩

/-- Scalar extension commutes with the fibre product over the base field. -/
private def square_iso (p : X ⟶ space k) :
    geometricSpace (pullback.fst p p ≫ p) ≅
      pullback (geometricStructure p) (geometricStructure p) := by
  let Ω := AlgebraicClosure k
  let r := pullback.fst p p ≫ p
  let a := fieldExtensionMap (K := k) Ω
  have H := IsPullback.of_hasPullback p a
  have G := (ZeroCycle.extendMap_square Ω r p (pullback.snd p p)
    pullback.condition.symm).flip.paste_horiz (IsPullback.of_hasPullback p p)
  change IsPullback _ _ p (pullback.fst p a ≫ p) at G
  rw [H.w] at G
  exact (G.of_right' H).isoPullback

theorem first_square [NumberField k] (hp : Variety p) (hz : FirstZeros p) :
    FirstZeros (pullback.fst p p ≫ p) := by
  intro n hn
  let Ω := AlgebraicClosure k
  let e := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  let w := geometricStructure p
  have hw : Variety w := ProjectiveSpace.variety_extension p hp (fieldExtensionMap Ω)
  haveI := hz n hn
  haveI : Subsingleton (H (pullback w w) n 1) := by
    suffices h : ∀ u : H (pullback w w) n 1, u = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro u
    obtain ⟨x,y,h⟩ := Weil.Kummer.pair_sum e w w hw hw (square_variety hw) hn
      (by decide : 0 < 1) (by decide) (hz n hn) u
    rw [← h,Subsingleton.elim x 0,Subsingleton.elim y 0,map_zero,map_zero,add_zero]
  exact (roots_bijective (square_iso p).hom n 1).2.subsingleton

end
end ConjectureE.Transfer.SymmetricTrace
