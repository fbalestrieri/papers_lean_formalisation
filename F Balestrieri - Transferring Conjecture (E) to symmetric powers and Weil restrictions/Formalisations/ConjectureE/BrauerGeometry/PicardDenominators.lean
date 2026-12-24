import ConjectureE.BrauerGeometry.PicardFrame
import ConjectureE.GeometricCohomology.Restriction.RationalFormula

/-! # Common homogeneous denominators for finitely many frames -/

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

open AuxiliaryProduct ProjectiveSpace GeometricCohomology.Adjunction
open MvPolynomial hiding support
attribute [local instance] MvPolynomial.gradedAlgebra

variable [IsIntegral X] {m n d r : ℕ} {j : X ⟶ Proj (projGrading ℂ n)}
    {hj : j ≫ projectiveStructure ℂ n = p}
local notation "η" => genericPoint X
local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable {l a : Fin (n+1)}

theorem denominators (s : Coords j η l) (f : X → X.functionFieldˣ) (I : Finset X) :
    ∃ (d : ℕ) (u : X.functionField), u ≠ 0 ∧
      ∀ i ∈ I, ∃ P : Poly, P.IsHomogeneous d ∧ s.ev P * (f i).val = u := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,fun i h => (Finset.notMem_empty i h).elim⟩
  | @insert i I _ ih =>
    obtain ⟨d,u,hu,h⟩ := ih
    obtain ⟨k,A,B,hA,hB,hn,he⟩ := generic_fraction s 0 (f i)
    obtain ⟨m,U,V,hU,hV,hv,hf⟩ := generic_fraction s 0 (Units.mk0 u hu)
    have hV' : s.ev V ≠ 0 := by
      intro hz
      exact hv (by rw [hf,hz,mul_zero])
    refine ⟨k+m+d,s.ev A * s.ev V * u,mul_ne_zero (mul_ne_zero hn hV') hu,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with e|ht
    · subst t
      obtain ⟨R,hR,hr⟩ := pivot_power s d
      refine ⟨B*U*R,(hB.mul hU).mul hR,?_⟩
      change s.ev U = u * s.ev V at hf
      rw [map_mul,map_mul,hf,hr,he]
      ring
    obtain ⟨P,hP,hp⟩ := h t ht
    refine ⟨A*V*P,(hA.mul hV).mul hP,?_⟩
    rw [map_mul,map_mul,mul_assoc _ (s.ev P),hp]

variable (P : Frames z)

abbrev Frames.gen (i : X) := through_of_mem (P.mem i)

def Frames.base (i : X) := Pic.Frame.ratio (P.gen i) (P.gen η)

theorem Frames.base_div (i b : X) :
    P.base i / P.base b = Pic.Frame.ratio (P.gen i) (P.gen b) := ratio_div ..

/-- Homogeneous multipliers for a finite set of frames that cover X.
Their common generic value is measured relative to a single base frame. -/
structure Multipliers (P : Frames z) (s : Coords j η l) where
  I : Finset X
  covers : ∀ t : X, ∃ i : I, t ∈ (P.frame i).domain
  d : ℕ
  F : I → Poly
  homogeneous : ∀ i, (F i).IsHomogeneous d
  u : X.functionField
  nonzero : u ≠ 0
  eq : ∀ i, s.ev (F i) * (P.base i).val = u

theorem multipliers [CompactSpace X] (s : Coords j η l) : Nonempty (Multipliers P s) := by
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun i => (P.frame i).domain)
    (fun i => (P.frame i).test.hom.isOpenMap.isOpen_range)
    (fun t _ => Set.mem_iUnion.mpr ⟨t,P.mem t⟩)
  obtain ⟨d,u,hu,h⟩ := denominators s P.base I
  choose F hF he using fun i : I => h i i.property
  refine ⟨I,?_,d,F,hF,u,hu,he⟩
  intro t
  obtain ⟨i,hi,ht⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ t))
  exact ⟨⟨i,hi⟩,ht⟩

theorem stalk_trans (ha : At (genericMorphism X) A) (hb : At (genericMorphism X) B)
    {x : Pt p} (hA : support x ∈ A.domain) (hB : support x ∈ B.domain) :
    ∃ b : X.presheaf.stalk (support x),
      algebraMap _ X.functionField b = (Pic.Frame.ratio ha hb).val ∧
      (Scheme.stalkClosedPointTo (morphism x)).hom b = trans A B x := by
  let W := cross A B
  obtain ⟨g,hg⟩ := Pic.through_left _ W (Pic.through_meet ha hb)
  have hc : Pic.Through (X.fromSpecStalk (support x)) W := by
    unfold Pic.Through
    rw [Scheme.range_fromSpecStalk]
    exact fun _ h => h.mem_open W.hom.isOpenMap.isOpen_range (cross_range hA hB)
  obtain ⟨v,hv⟩ := Pic.through_left _ W hc
  let w := Scheme.stalkClosedPointTo (morphism x)
  have hw : (Spec.map w ≫ v) ≫ W.hom = morphism x := by
    rw [Category.assoc,hv]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  refine ⟨(unitValue v (coeff A B)).val,?_,?_⟩
  · rw [ratio_eq ha hb g hg _ _ (coeff_eq A B),unitValue_generic g W.hom hg _ v hv]
    rfl
  · rw [trans_eq hA hB,
      ratio_eq (at_point hA) (at_point hB) _ hw _ _ (coeff_eq A B),unitValue_spec]
    rfl

namespace Multipliers

variable {P} {s : Coords j (genericPoint X) l} (M : Multipliers P s)

theorem ev_nonzero (i : M.I) : s.ev (M.F i) ≠ 0 := by
  intro h
  exact M.nonzero (by rw [← M.eq i,h,zero_mul])

theorem ev_trans (i b : M.I) (t : Coords j η a) :
    t.ev (M.F i) * (Pic.Frame.ratio (P.gen i) (P.gen b)).val = t.ev (M.F b) := by
  rw [← P.base_div,Units.val_div_eq_div_val,s.scale_ev t (M.homogeneous i),
    s.scale_ev t (M.homogeneous b),mul_assoc,← mul_div_assoc,
    M.eq i,← M.eq b,mul_div_cancel_right₀ _ (P.base b).ne_zero]

theorem value_trans [IsClosedImmersion j] (i b : M.I) {x : Pt p}
    (hi : support x ∈ (P.frame i).domain) (hb : support x ∈ (P.frame b).domain)
    (hx : x ∈ patch hj a) :
    value hj a (M.F i) x * trans (P.frame i) (P.frame b) x = value hj a (M.F b) x := by
  obtain ⟨t⟩ := generic_coords hx
  obtain ⟨s'⟩ := Coords.exists_coords (in_patch hx)
  obtain ⟨r,hr,h⟩ := stalk_trans (P.gen i) (P.gen b) hi hb
  have he : s'.ev (M.F i) * r = s'.ev (M.F b) := by
    apply IsFractionRing.injective _ X.functionField
    rw [map_mul,generic_eval t s',hr,generic_eval t s',M.ev_trans]
  rw [stalk_value hx s',← h,← map_mul,he,← stalk_value hx s']

end Multipliers

end
end ConjectureE.BrauerGeometry.Picard
