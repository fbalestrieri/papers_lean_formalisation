import ConjectureE.BrauerGeometry.FibreCommon
import ConjectureE.BrauerGeometry.TensorFrames
import ConjectureE.DivisionTheory.DivisionFiniteStage

/-! # Framed tagged points over finite Galois extensions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight.Fibre
open SheafLift SheafLift.RootTrace Infinitesimal ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 840000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n m : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {z : Representative X n} {A : Trivialization y z}

/-- Every tagged geometric point lies over a point defined over a
finite Galois intermediate field, with the same chart and tag. -/
theorem finite_stage [IsGalois F L] (P : Point A L) :
    ∃ (E : FiniteGaloisIntermediateField F L) (Q : Point A E),
      Q.extend E.toIntermediateField.val = P := by
  let φ : F →+* P.C.U.R := (Spec.preimage P.C.U.map).hom
  have he : spec φ = P.C.U.map := Spec.map_preimage _
  have hf : φ.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom φ)).mp
    change LocallyOfFiniteType (spec φ)
    rw [he]
    infer_instance
  have hh : P.r.comp φ = algebraMap F L := spec_eq (by
    rw [← spec_comp,he]
    exact P.hr)
  obtain ⟨E,hE⟩ := DivisionTheory.Division.finite_stage_galois hf hh
  let r := P.r.codRestrict E.toIntermediateField hE
  have eq : r.comp φ = algebraMap F E :=
    RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun hh x)
  have hr : spec r ≫ P.C.U.map = toBase F E := by rw [← he,spec_comp,eq];rfl
  exact ⟨E,⟨P.C,P.tag,r,hr⟩,rfl⟩

open Twisted
variable (A : Trivialization y z) {E : Twisted z ⊤ 1} (D : Coordinates E)

/-- Choose a tag after restricting an arbitrary twisted probe whose
underlying étale map meets the point. -/
theorem point_above (L : Type) [Field L] [IsAlgClosed L] [Algebra F L]
    (a : Twist.Point z ⊤) (ha : y (IsLocalRing.closedPoint F) ∈ Set.range a.P.map) :
    ∃ P : Point A L, Nonempty (Twist.Arrow a P.C.a) := by
  let T : (space F).Etale := MorphismProperty.Over.mk _ (𝟙 _) (by infer_instance)
  obtain ⟨U,_,r,w,_,hr,_⟩ := Refine.above (T := T) (f := y) (𝟙 X) y
    (by change y ≫ 𝟙 X = 𝟙 _ ≫ y; simp) a a.P.map (Category.comp_id _)
    (IsLocalRing.closedPoint F) ha
  let C : Chart y z := ⟨U,a,r,hr⟩
  obtain ⟨B,g,v,_,⟨t⟩⟩ := A.cover C w
  haveI : Nonempty (space B.U.R : Scheme.{0}) := ⟨v⟩
  obtain ⟨x,hx⟩ := SpreadCover.field_point B.U.map (toBase F L)
  let s : B.U.R →+* L := (Spec.preimage x).hom
  exact ⟨⟨B,t,s,by rw [show spec s = x from Spec.map_preimage _]; exact hx⟩,⟨g.twist⟩⟩

theorem geometric_frame (h : E.Bundle (m+1)) (L : Type) [Field L] [IsAlgClosed L]
    [Algebra F L] : ∃ (P : Point A L) (H : Veronese.Frame D m),
      Nonempty (Twist.Arrow H.pt P.C.a) := by
  obtain ⟨H,hH⟩ := Veronese.frame_cover D h (y (IsLocalRing.closedPoint F))
  obtain ⟨P,hP⟩ := point_above A L H.pt hH
  exact ⟨P,H,hP⟩

theorem finite_frame [CharZero F] (h : E.Bundle (m+1)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L)
      (_ : IsGalois F L) (P : Point A L) (H : Veronese.Frame D m),
      Nonempty (Twist.Arrow H.pt P.C.a) := by
  obtain ⟨P,H,hP⟩ := geometric_frame A D h (AlgebraicClosure F)
  obtain ⟨L,Q,rfl⟩ := finite_stage P
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,Q,H,hP⟩

theorem finite_framed_lift [CharZero F] (h : E.Bundle (m+1)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L)
      (_ : IsGalois F L) (P : Point A L) (H : Veronese.Frame D m)
      (g : Twist.Arrow H.pt P.C.a),
      spec (P.scalar.comp g.hom) ≫ H.pt.P.map = toBase F L ≫ y := by
  obtain ⟨L,_,_,_,_,P,H,⟨g⟩⟩ := finite_frame A D h
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,P,H,g,P.scalar_along g⟩

end
end ConjectureE.Gabber.Twist.Weight.Fibre
