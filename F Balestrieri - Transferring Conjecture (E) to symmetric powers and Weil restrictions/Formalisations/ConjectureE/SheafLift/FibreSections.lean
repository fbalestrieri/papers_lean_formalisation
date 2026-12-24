import ConjectureE.EtaleScheme.CoverTransitivity
import ConjectureE.SheafLift.GeometricPicard

/-! # Realising invariant functions on the geometric fibre by Kummer sections -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

namespace Cyclic
open EtaleScheme
variable {X : Scheme.{0}} {U V W : X.Etale} {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω]
    {η : space Ω ⟶ X} {n : ℕ}

abbrev coverOf (U : X.Etale) [IsFinite U.hom] : Cover X := {X := U.left, p := U.hom, etale := U.prop}

abbrev Fibre (U : X.Etale) (η : space Ω ⟶ X) :=
  {u : space Ω ⟶ U.left // u ≫ U.hom = η}

def image (j : V ⟶ U) (x : Fibre V η) : Fibre U η :=
  ⟨x.val ≫ j.left,by rw [Category.assoc,MorphismProperty.Over.w,x.property]⟩

omit [IsAlgClosed Ω] in
theorem image_comp (a : W ⟶ V) (b : V ⟶ U) (x : Fibre W η) :
    image (a ≫ b) x = image b (image a x) := Subtype.ext (Category.assoc ..).symm

structure Marked (U : X.Etale) (η : space Ω ⟶ X) where
  T : X.Etale
  [finite : IsFinite T.hom]
  [integral : IsIntegral T.left]
  j : T ⟶ U
  x : Fibre T η

attribute [instance] Marked.finite Marked.integral

theorem marked_cover [IsIntegral X] (p : X ⟶ space k) [Smooth p] [QuasiCompact p]
    (U : X.Etale) [IsFinite U.hom] (η : space Ω ⟶ X) :
    Covers (fun i : Marked U η => i.j) := by
  intro u
  haveI := U.prop
  obtain ⟨O,hO,hi,hc⟩ := integral_neighbourhood (U.hom ≫ p) (U.left.fromSpecResidueField u)
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ U.hom) (by infer_instance)
  haveI : IsFinite V.hom := inferInstanceAs (IsFinite (O.ι ≫ U.hom))
  let j : V ⟶ U := MorphismProperty.Over.homMk O.ι rfl
  haveI : IsIntegral V.left := hi
  haveI : Nonempty (coverOf V).X := inferInstanceAs (Nonempty O.toScheme)
  obtain ⟨x⟩ := (coverOf V).nonempty η
  exact ⟨⟨V,j,x⟩,hO ⟨IsLocalRing.closedPoint _,Scheme.fromSpecResidueField_apply _ _⟩⟩

theorem finite_arrow [IsFinite U.hom] [IsFinite V.hom] (a : V ⟶ U) : IsFinite a.left := by
  haveI : IsFinite (a.left ≫ U.hom) := by rw [MorphismProperty.Over.w]; infer_instance
  exact IsFinite.of_comp a.left U.hom

theorem finite_pullback {S : X.Etale} [IsFinite U.hom] [IsFinite V.hom] [IsFinite S.hom]
    (a : V ⟶ U) (b : S ⟶ U) : IsFinite (pullback a b).hom := by
  haveI : IsFinite (pullback.fst a b).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (left_square _ _).flip (finite_arrow b)
  rw [← MorphismProperty.Over.w (pullback.fst a b)]
  infer_instance

variable [IsIntegral X] [IsFinite U.hom]

theorem overlap_point (i j : Marked U η) (a : V ⟶ i.T) (b : V ⟶ j.T)
    (e : a ≫ i.j = b ≫ j.j) [Nonempty V.left] :
    ∃ (x : Fibre i.T η) (y : Fibre j.T η), image i.j x = image j.j y := by
  let W := pullback i.j j.j
  haveI : IsFinite W.hom := finite_pullback i.j j.j
  haveI : Nonempty (coverOf W).X := ⟨(pullback.lift a b e).left (Classical.arbitrary V.left)⟩
  obtain ⟨t⟩ := (coverOf W).nonempty η
  refine ⟨image (pullback.fst i.j j.j) t,image (pullback.snd i.j j.j) t,?_⟩
  rw [← image_comp,← image_comp,pullback.condition]

def Invariant (f : Fibre U η → Label n) : Prop :=
  ∀ (g : Fundamental η) x, f (onFibre (coverOf U) g x) = f x

theorem on_mark (f : Fibre U η → Label n) (hf : Invariant f) (i : Marked U η)
    (t : Fibre i.T η) : f (image i.j t) = f (image i.j i.x) := by
  let a : coverOf i.T ⟶ coverOf U := ⟨i.j.left,MorphismProperty.Over.w _⟩
  haveI : IsIntegral (coverOf i.T).X := i.integral
  obtain ⟨g,hg⟩ := EtaleScheme.transitive (coverOf i.T) i.x t
  change f (mapPoint a t) = f (mapPoint a i.x)
  rw [← hg,← onFibre_naturality]
  exact hf g _

theorem invariant_section [NeZero n] (p : X ⟶ space k) [Smooth p] [QuasiCompact p] {ζ : k}
    (h : IsPrimitiveRoot ζ n) (f : Fibre U η → Label n) (hf : Invariant f) :
    ∃ t : Sec (rootsOfUnity X n) U, ∀ i : Marked U η, res _ i.j t = shift p h (f (image i.j i.x)) i.T := by
  apply glue_cover _ (marked_cover p U η)
  intro V i j a b e
  rcases isEmpty_or_nonempty V.left with hV|hV
  · exact eq_empty _ _
  obtain ⟨x,y,he⟩ := overlap_point i j a b e
  rw [shift_res,shift_res,← on_mark f hf i x,← on_mark f hf j y,he]

end Cyclic

end
end ConjectureE.SheafLift
