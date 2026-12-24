import ConjectureE.BrauerGeometry.PicardExponential
import ConjectureE.BrauerGeometry.PicardOrders

/-! # Complex analytic transition functions of étale Picard frames -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

open ConjectureEGeometry.ComplexPoints ConjectureEGeometry.AuxiliaryTopology
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Hypersurface
open Pic.Frame

variable {p : X ⟶ Spec CField} {z : Pic.Rep X} {A B : Pic.Frame z}

theorem evaluated_continuous (u : Γ(Y,⊤)ˣ) :
    Continuous (fun x : Points Y => ((unitValue x u).val : ℂ)) := by
  apply continuous_def.mpr
  intro W hW
  apply open_chart_iff.mpr
  intro R j
  convert hW.preimage (continuous_value (unitValue j u).val) using 1
  ext x
  change (unitValue (Spec.map x ≫ j) u).val ∈ W ↔ _
  rw [unitValue_spec]
  rfl

theorem evaluated_hol {f : Pt p → ℂ} {x : Pt p}
    (i : Y ⟶ X) [IsOpenImmersion i] (u : Γ(Y,⊤)ˣ)
    (hx : ∃ t, t ≫ i = morphism x)
    (he : ∀ (y : Pt p) (t : Spec CField ⟶ Y), t ≫ i = morphism y → f y = (unitValue t u).val) :
    HolAt (arcs p) f x := by
  obtain ⟨t,ht⟩ := hx
  constructor
  · have H : t ≫ i ≫ p = sp (RingHom.id ℂ) := by
      rw [← Category.assoc,ht]
      exact x.property
    let y : Pt (i ≫ p) := ⟨t,H⟩
    have e : pointsAtMap i p (RingHom.id ℂ) y = x := Subtype.ext ht
    rw [← e,← (embedding_over i p).continuousAt_iff]
    exact ((evaluated_continuous u).comp continuous_subtype_val).continuousAt.congr
      (Filter.Eventually.of_forall fun z => (he _ z.val rfl).symm)
  · intro c z hc hz
    have ht' : (morphism ∘ c) z = t ≫ i := by rw [Function.comp_apply,hz,ht]
    have h : Holomorphic (morphism ∘ c) z :=
      (show ∀ᶠ w in 𝓝 z, Holomorphic _ w from hc).self_of_nhds
    obtain ⟨b,⟨R,j,g,hg,ha⟩,hb⟩ := h.lift i ⟨t,ht'⟩
    apply (ha (unitValue j u).val).congr
    filter_upwards [hg,hb] with w hw hw'
    change morphism (c w) = b w ≫ i at hw'
    change _ = f (c w)
    rw [he _ _ hw'.symm,hw]
    exact (congrArg Units.val (unitValue_spec (CommRingCat.ofHom (g w)) j u)).symm

theorem at_point {x : Pt p} (h : support x ∈ A.domain) : At (morphism x) A := by
  rintro _ ⟨t,rfl⟩
  rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
  exact h

open scoped Classical in
def trans (A B : Pic.Frame z) (x : Pt p) : ℂ :=
  if h : support x ∈ A.domain ∧ support x ∈ B.domain
  then (Pic.Frame.ratio (at_point h.1) (at_point h.2)).val else 0

theorem trans_eq {x : Pt p} (ha : support x ∈ A.domain) (hb : support x ∈ B.domain) :
    trans A B x = (Pic.Frame.ratio (at_point ha) (at_point hb)).val :=
  dif_pos ⟨ha,hb⟩

theorem trans_hol {x : Pt p} (ha : support x ∈ A.domain) (hb : support x ∈ B.domain) :
    HolAt (arcs p) (trans A B) x := by
  refine evaluated_hol (cross A B).hom (coeff A B)
    (Pic.through_left _ _ (Pic.through_meet (at_point ha) (at_point hb))) ?_
  intro y t ht
  have ha' : At (morphism y) A :=
    Pic.through_of_lift (i := t ≫ (left A B).left)
      (by rw [Category.assoc,MorphismProperty.Over.w,ht])
  have hb' : At (morphism y) B :=
    Pic.through_of_lift (i := t ≫ (right A B).left)
      (by rw [Category.assoc,MorphismProperty.Over.w,ht])
  rw [trans_eq (ha' (Set.mem_range_self _)) (hb' (Set.mem_range_self _)),
    ratio_eq ha' hb' t ht (left A B) (right A B) (coeff_eq A B)]
  rfl

/-- Frames indexed by all scheme points, so that quotient bundles are
represented on a common refinement without changing the index type. -/
structure Frames (z : Pic.Rep X) where
  frame : X → Pic.Frame z
  mem : ∀ i, i ∈ (frame i).domain

namespace Frames

variable {w : Pic.Rep X} (P : Frames z) (Q : Frames w)

def line (p : X ⟶ Spec CField) : Line (arcs p) X where
  U i := support ⁻¹' (P.frame i).domain
  opened i := ((P.frame i).test.hom.isOpenMap.isOpen_range.preimage (continuous_support p))
  covered x := ⟨support x,P.mem _⟩
  g i j := trans (P.frame i) (P.frame j)
  hol _ _ _ h := trans_hol h.1 h.2
  self _ _ h := by rw [trans_eq h h,Pic.Frame.ratio_self]; rfl
  cocycle _ _ _ _ ha hb hc := by
    rw [trans_eq ha hb,trans_eq hb hc,trans_eq ha hc]
    exact congrArg Units.val (ratio_mul (at_point ha) (at_point hb) (at_point hc))

def quotient : Frames (z-w) where
  frame i := diff (P.frame i) (Q.frame i)
  mem i := diff_mem (P.mem i) (Q.mem i)

theorem subdomain (i : X) :
    ((P.quotient Q).frame i).domain ⊆ (P.frame i).domain ∩ (Q.frame i).domain := by
  rintro _ ⟨y,rfl⟩
  exact ⟨⟨(Pic.fst _ _).left y,congrArg (fun f => f y)
      (MorphismProperty.Over.w (Pic.fst (P.frame i).test (Q.frame i).test))⟩,
    ⟨(Pic.snd _ _).left y,congrArg (fun f => f y)
      (MorphismProperty.Over.w (Pic.snd (P.frame i).test (Q.frame i).test))⟩⟩

theorem quotient_g (i j : X) (x : Pt p) (hi : x ∈ ((P.quotient Q).line p).U i)
    (hj : x ∈ ((P.quotient Q).line p).U j) :
    ((P.quotient Q).line p).g i j x = (P.line p).g i j x / (Q.line p).g i j x := by
  obtain ⟨a,c⟩ := P.subdomain Q i hi
  obtain ⟨b,d⟩ := P.subdomain Q j hj
  change trans _ _ _ = trans _ _ _ / trans _ _ _
  rw [trans_eq hi hj,trans_eq a b,trans_eq c d]
  simpa only [Units.val_div_eq_div_val] using congrArg Units.val (diff_ratio (at_point a) (at_point b) (at_point c) (at_point d))

end Frames

open Logarithm

/-- The relation, independent of choices of local logarithms for the
purpose of finite generation, linking Picard and degree-two integers. -/
def Links (p : X ⟶ Spec CField) (x : Pic.H X) (w : (periods (Pt p)).H 2) : Prop :=
  ∃ (z : Pic.Rep X) (P : Frames z), Pic.cls z = x ∧ Nonempty (Witness (P.line p) w)

theorem links (p : X ⟶ Spec CField) (x : Pic.H X) : ∃ w, Links p x w := by
  obtain ⟨z,rfl⟩ := Pic.onto x
  choose P hP using near z
  let Q : Frames z := ⟨P,hP⟩
  obtain ⟨w,h⟩ := witness (Q.line p)
  exact ⟨w,z,Q,rfl,h⟩

theorem Links.sub {x y : Pic.H X} {v w : (periods (Pt p)).H 2}
    (h : Links p x v) (g : Links p y w) : Links p (x-y) (v-w) := by
  obtain ⟨z,P,rfl,⟨a⟩⟩ := h
  obtain ⟨t,Q,rfl,⟨b⟩⟩ := g
  exact ⟨z-t,P.quotient Q,map_sub (Pic.classMap X) _ _,
    a.sub b (fun i _ h => P.subdomain Q i h) (P.quotient_g Q)⟩

end
end ConjectureE.BrauerGeometry.Picard
