import Transfer.BirationalProjective
import Hironaka.Scheme.Smooth.ExceptionalBundle
import Hironaka.Scheme.BlowUpSequence.SmoothCenter

/-! # The fibres of a smooth blow-up are connected by affine lines -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData

theorem linked_post {f : Y ⟶ X} {g : T ⟶ S} {i : S ⟶ X} {j : T ⟶ Y}
    (sq : IsPullback j g f i) {a b : space K ⟶ T}
    (h : Linked g a b) : Linked f (a ≫ j) (b ≫ j) := by
  obtain ⟨v,h₀,h₁,hv⟩ := h
  refine ⟨v ≫ j,by rw [← Category.assoc,h₀],by rw [← Category.assoc,h₁],?_⟩
  rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,hv,Category.assoc,Category.assoc]

theorem over_chart {f : Y ⟶ X} {g : T ⟶ S} {i : S ⟶ X} {j : T ⟶ Y}
    (sq : IsPullback j g f i) (H : FibreLines g) {x y : space K ⟶ Y}
    (e : x ≫ f = y ≫ f) (z : space K ⟶ S) (hz : z ≫ i = x ≫ f) :
    ∃ t, Linked f x t ∧ Linked f y t := by
  let a := sq.lift _ _ hz.symm
  let b := sq.lift _ _ (hz.trans e).symm
  have ha : a ≫ j = x := sq.lift_fst ..
  have hb : b ≫ j = y := sq.lift_fst ..
  have h : a ≫ g = b ≫ g := (sq.lift_snd ..).trans (sq.lift_snd ..).symm
  obtain ⟨w,hw,hw'⟩ := H K a b h
  exact ⟨w ≫ j,ha ▸ linked_post sq hw,hb ▸ linked_post sq hw'⟩

theorem mono_lines (f : Y ⟶ X) [Mono f] : FibreLines f := by
  intro L _ a b e
  rw [(cancel_mono f).mp e]
  exact ⟨_,Linked.refl _ _,Linked.refl _ _⟩

theorem point_in_open (x : space K ⟶ X) (U : X.Opens)
    (hx : x (IsLocalRing.closedPoint K) ∈ U) :
    ∃ z, z ≫ U.ι = x := by
  have hr : Set.range x ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rwa [Subsingleton.elim t (IsLocalRing.closedPoint K)]
  exact ⟨_,IsOpenImmersion.lift_fac U.ι x hr⟩

theorem chart_at [PerfectField k] (p : X ⟶ space k) (n : ℕ)
    [SmoothOfRelativeDimension n p] (Z : X.IdealSheafData)
    [Smooth (Z.subschemeι ≫ p)] {x : X} (hx : x ∈ Z.support) :
    ∃ (y : X) (r : ℕ) (E : EtaleCoordinatesAdapted p n r Z y), r ≤ n ∧ x ∈ E.U.1 := by
  haveI := SmoothOfRelativeDimension.smooth n p
  haveI := LocallyOfFiniteType.jacobsonSpace p
  let D := {y : X // IsClosed ({y} : Set X) ∧ y ∈ Z.support}
  choose r h using fun y : D => exists_etaleCoordinatesAdapted_of_smooth p n Z y.property.2 y.property.1
  let E (y : D) := (h y).some
  have hu := iSup_eq_top_of_forall_isClosed Z (fun y => (E y).U.1) (fun y => (E y).mem)
  have he : x ∈ (⨆ y : D, (E y).U.1) ⊔ Z.support.compl := by rw [hu]; trivial
  have hv := (TopologicalSpace.Opens.mem_sup.mp he).resolve_right (fun a => a hx)
  obtain ⟨y,hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hv
  have hc : CoordinateSubspace.center n (min (r y) n) = CoordinateSubspace.center n (r y) := by
    ext i
    change i.val < _ ↔ i.val < _
    simp
  have hc' : coordinateSubspace k n (min (r y) n) = coordinateSubspace k n (r y) := by
    unfold coordinateSubspace CoordinateSubspace.centerIdeal
    rw [hc]
  exact ⟨y.val,min (r y) n,⟨(E y).U,(E y).mem,(E y).v,(E y).etale,
    by rw [hc']; exact (E y).adapted⟩,min_le_right _ _,hy⟩

/-- Smooth centres need not be of pure codimension. Around each point
use the local codimension and the exceptional projective bundle. -/
theorem blowup_lines [PerfectField k] (p : X ⟶ space k) (n : ℕ)
    [SmoothOfRelativeDimension n p] (Z : X.IdealSheafData)
    [Smooth (Z.subschemeι ≫ p)] : FibreLines Z.blowUpπ := by
  intro L _ a b e
  let x := a ≫ Z.blowUpπ
  by_cases hx : x (IsLocalRing.closedPoint L) ∈ Z.support
  · obtain ⟨y,r,E,hr,hy⟩ := chart_at p n Z hx
    obtain ⟨z,hz⟩ := point_in_open x E.U.1 hy
    let W := Z.comap E.U.1.ι
    have hm : z (IsLocalRing.closedPoint L) ∈ Set.range W.subschemeι := by
      rw [range_subschemeι,support_comap]
      change (E.U.1.ι) (z _) ∈ Z.support
      rw [← Scheme.Hom.comp_apply,hz]
      exact hx
    obtain ⟨w,hw⟩ := Disc.lift_field W.subschemeι z hm
    obtain ⟨q,hq⟩ := exists_isPullback_exceptional_proj E hr
    let sq := (isPullback_subschemeMap_comap W.blowUpπ W).flip.paste_horiz
      (isPullback_restrictHom Z E.U.1).flip
    exact over_chart sq ((proj_lines k r).change hq.flip) e w
      (by rw [← Category.assoc,hw]; exact hz)
  obtain ⟨w,hw⟩ := point_in_open x Z.support.compl hx
  haveI := blowUp.isIso_π_restrict_compl_support Z
  exact over_chart (isPullback_morphismRestrict Z.blowUpπ Z.support.compl).flip
    (mono_lines _) e w hw

end
end ConjectureE.Transfer.Birational
