import ConjectureE.SheafLift.PointedCover

/-! # Sections of finite étale covers after shrinking the base -/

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

open CurveMap
variable {k : Type} [Field k] [CharZero k]

open ChowFiniteOrder

def SimpleFibres (f : X ⟶ Y) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (u : space F ⟶ Y),
    TrivialCovers (pullback f u)

theorem SimpleFibres.change {f : X ⟶ Y} (h : SimpleFibres f) {i : S ⟶ X}
    {a : S ⟶ T} {b : T ⟶ Y} (c : IsPullback i a f b) : SimpleFibres a := by
  intro F _ _ _ u
  let d := (IsPullback.of_hasPullback a u).paste_horiz c
  exact TrivialCovers.of_iso d.isoPullback.hom (h F (u ≫ b))

theorem SimpleFibres.over {f : X ⟶ space k} (h : SimpleFibres f) :
    GeometricallySimplyConnected f :=
  h (AlgebraicClosure k) (fieldExtensionMap (AlgebraicClosure k))

variable [IsIntegral Y] (p : Y ⟶ space k) [Smooth p] [QuasiCompact p] (f : X ⟶ Y)
    [Smooth f] [IsProper f] [GeometricallyIntegral f]

include p in
theorem cover_piece (hf : SimpleFibres f) (g : T ⟶ X) [IsFinite g] [Etale g]
    (s : Y ⟶ T) (hs : s ≫ g ≫ f = 𝟙 _) : ∃ t : X ⟶ T, t ≫ g = 𝟙 _ := by
  obtain ⟨W,hw,hi,hc⟩ := EtaleScheme.integral_neighbourhood (g ≫ f ≫ p)
    (genericMorphism Y ≫ s)
  have hr : Set.range s ⊆ Set.range W.ι := by
    have H := W.ι.isClosedMap.isClosed_range.preimage s.continuous
    have hh : genericPoint Y ∈ s ⁻¹' Set.range W.ι := by
      simpa only [Set.mem_preimage,Scheme.Hom.comp_apply,genericMorphism,Scheme.fromSpecStalk_closedPoint] using
        hw (Set.mem_range_self (f := genericMorphism Y ≫ s) (IsLocalRing.closedPoint Y.functionField))
    exact Set.range_subset_iff.mpr fun y => ((genericPoint_spec Y).specializes
      (Set.mem_univ y)).mem_closed H hh
  let l := IsOpenImmersion.lift W.ι s hr
  have hl : l ≫ W.ι = s := IsOpenImmersion.lift_fac ..
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom (Spec.preimage (genericMorphism Y ≫ p)).hom.injective
  haveI := pointed_cover p f (hf.change (IsPullback.of_hasPullback f
    (genericMorphism Y))).over (W.ι ≫ g) l (by rw [Category.assoc,← Category.assoc,hl,hs])
  exact ⟨inv (W.ι ≫ g) ≫ W.ι,by rw [Category.assoc,IsIso.inv_hom_id]⟩

end
end ConjectureE.SheafLift.LowDegree
