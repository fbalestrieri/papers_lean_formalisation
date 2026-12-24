import ConjectureE.SheafLift.CoverSection
import ConjectureE.SheafLift.LowDegreeDescent

/-! # Local vanishing of the first Kummer direct image -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {k : Type} [Field k] [CharZero k] (p : Y ⟶ space k) [Smooth p]
    (f : X ⟶ Y) [Smooth f] [IsProper f] [GeometricallyIntegral f]

omit [Smooth f] [IsProper f] [GeometricallyIntegral f] in
theorem change_fibres (hf : SimpleFibres f) (V : Y.Etale) : SimpleFibres (projTest f V) :=
  hf.change (IsPullback.of_hasPullback V.hom f).flip

include p in
theorem local_section (hf : SimpleFibres f) (U : Y.Etale) (t : U.left)
    (T : (changed f U).left.Etale) [IsFinite T.hom] [Surjective T.hom] :
    ∃ (V : Y.Etale) (j : V ⟶ U), t ∈ Set.range j.left ∧
      Nonempty (SliceTest.localTest (changeMap f j) ⟶ T) := by
  haveI := T.prop
  obtain ⟨V,j,hj,hint,ha,s,hs⟩ := refine_section p (U := U) (T.hom ≫ projTest f U) t
  let w := (changeMap f j).left
  let c := IsPullback.of_hasPullback T.hom w
  let sq := c.paste_vert (etaleBaseChange_square f j).flip
  let z := sq.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm)
  haveI := V.prop
  haveI : QuasiCompact (V.hom ≫ p) := (quasiCompact_iff_compactSpace (X := V.left) (Y := space k) (V.hom ≫ p)).mpr inferInstance
  obtain ⟨l,hl⟩ := cover_piece (Y := V.left) (X := (changed f V).left) (V.hom ≫ p) (projTest f V) (change_fibres f hf V)
    (pullback.snd T.hom w) z (sq.lift_snd ..)
  refine ⟨V,j,hj,⟨MorphismProperty.Over.homMk (l ≫ pullback.fst T.hom w) ?_⟩⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,hl]
  exact Category.id_comp w

include p in
theorem vanishing_first (hf : SimpleFibres f) (hn : 0 < n) :
    VanishingFirst f n := by
  intro U x t
  let A := changed f U
  let z := SliceTest.firstSection A n x
  obtain ⟨T,_,_,v,hv⟩ := LocalModels.global_cover z (KummerChart.around z (A.hom ≫ f ≫ p) hn)
  obtain ⟨V,j,hj,⟨l⟩⟩ := local_section p f hf U t T
  refine ⟨V,j,hj,?_⟩
  apply SliceTest.lift_first A (changeMap f j) x (res _ l v)
  rw [natural,hv,onTest_res]

end
end ConjectureE.SheafLift.LowDegree
