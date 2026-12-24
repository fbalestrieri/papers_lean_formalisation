import ConjectureE.SheafLift.HyperplaneMultiple

/-! # Fibrations whose geometric fibres are projective spaces -/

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

open Projective
variable {f : X ⟶ Y} {k : Type} [Field k]

def ProjectiveFibres (f : X ⟶ Y) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (t : space L ⟶ Y), Like L (pullback f t)

theorem ProjectiveFibres.simple (h : ProjectiveFibres f) : SimpleFibres f := by
  intro L _ _ _ t
  obtain ⟨d,⟨e⟩⟩ := h L t
  exact TrivialCovers.of_iso e.hom (projective_covers L d)

theorem ProjectiveFibres.change (h : ProjectiveFibres f) {i : S ⟶ X}
    {a : S ⟶ T} {b : T ⟶ Y} (c : IsPullback i a f b) : ProjectiveFibres a := by
  intro L _ _ u
  obtain ⟨d,⟨e⟩⟩ := h L (u ≫ b)
  let s := (IsPullback.of_hasPullback a u).paste_horiz c
  exact ⟨d,⟨s.isoPullback ≪≫ e⟩⟩

theorem ProjectiveFibres.integral (h : ProjectiveFibres f) : GeometricallyIntegral f := by
  letI : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
    ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro F _ t
  let L := AlgebraicClosure F
  let b := fieldExtensionMap (K := F) L
  obtain ⟨n,⟨e⟩⟩ := h.change (IsPullback.of_hasPullback f t) L b
  haveI := AuxiliaryProduct.projectiveSpace_integral L n
  haveI : IsIntegral (pullback (pullback.snd f t) b) := IsIntegral.of_isIso e.inv
  haveI : Surjective b := ⟨Function.surjective_to_subsingleton _⟩
  exact AuxiliaryProduct.integral_of_flat_surjective (pullback.fst (pullback.snd f t) b)

variable [CharZero k] [IsIntegral Y] (p : Y ⟶ space k) [Smooth p]
    (f : X ⟶ Y) [Smooth f] [IsProper f]

include p in
omit [Smooth p] in
theorem generic_multiple (h : ProjectiveFibres f) (hp : ProjectiveOver (f ≫ p))
    (b : Pic.H (pullback f (geomPoint Y))) :
    ∃ (m : ℕ) (_ : 0 < m) (x : Pic.H X),
      m • b = cohomologicalPullback (pullback.fst f (geomPoint Y)) 1 x := by
  obtain ⟨d,j,hj,he⟩ := hp
  obtain ⟨z,D,hD⟩ := hyperplane k d
  let q := pullback.snd f (geomPoint Y)
  let i := pullback.fst f (geomPoint Y)
  haveI := h.integral
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom (Spec.preimage (ChowFiniteOrder.genericMorphism Y ≫ p)).hom.injective
  have ht : (i ≫ j) ≫ AuxiliaryProduct.projectiveStructure k d = q ≫ geomPoint Y ≫ p := by
    rw [Category.assoc,he,← Category.assoc,show i ≫ f = q ≫ geomPoint Y from pullback.condition,
      Category.assoc]
  obtain ⟨m,hm,r,hr⟩ := hyper_multiple q (h _ (geomPoint Y)) hD ht
    (fun a ha hb => by
      apply pullback.hom_ext
      · exact (cancel_mono j).mp ((Category.assoc ..).trans ha |>.trans (Category.id_comp _).symm)
      · exact hb.trans (Category.id_comp _).symm) b
  refine ⟨m,hm,r • cohomologicalPullback j 1 (Pic.cls z),?_⟩
  rw [map_zsmul,← cohomologicalPullback_comp]
  exact hr

end
end ConjectureE.SheafLift.LowDegree
