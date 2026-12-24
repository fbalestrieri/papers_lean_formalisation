import ConjectureEGeometry.AuxiliaryFundamentalGroup
import ConjectureE.GeometricCohomology.Jets.SmoothCut
import Mathlib.RingTheory.Henselian

/-! # Open immersions on complex scheme points -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

theorem continuous_value {A : CommRingCat.{0}} (a : A) :
    Continuous (fun x : AffinePoints A => evaluator x a) :=
  (continuous_apply a).comp (continuous_induced_dom (f := @evaluator A))

theorem open_chart_iff {U : Set (Points X)} :
    IsOpen U ↔ ∀ (A : CommRingCat.{0}) (j : Spec A ⟶ X), IsOpen (ComplexPoints.chart j ⁻¹' U) := by
  change IsOpen[⨆ j : ComplexPoints.Chart X,
    TopologicalSpace.coinduced (ComplexPoints.chart j.2) inferInstance] U ↔ _
  rw [isOpen_iSup_iff]
  simp only [isOpen_coinduced,Sigma.forall]

variable {R : CommRingCat.{0}}

def affineAway (a : R) : Set (AffinePoints R) := {x | evaluator x a ≠ 0}

theorem affineAway_open (a : R) : IsOpen (affineAway a) :=
  (isClosed_eq (continuous_value a) (continuous_const (y := 0))).isOpen_compl

abbrev ring (x : AffinePoints R) := CommRingCat.Hom.hom (R := R) (S := CField) x

def localize (a : R) (x : affineAway a) : AffinePoints (.of (Localization.Away a)) :=
  CommRingCat.ofHom (IsLocalization.Away.lift a (g := ring x.val)
    (isUnit_iff_ne_zero.mpr x.property) : Localization.Away a →+* ℂ)

theorem localize_image (a : R) (x : affineAway a) (b : R) :
    evaluator (localize a x) (algebraMap R (Localization.Away a) b) = evaluator x.val b :=
  IsLocalization.Away.lift_eq _ (g := ring x.val) (isUnit_iff_ne_zero.mpr x.property) _

theorem continuous_localize (a : R) : Continuous (localize a) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro b
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj a b
  have he (x : affineAway a) :
      evaluator (localize a x) b = evaluator x.val c / evaluator x.val a ^ n := by
    apply (eq_div_iff (pow_ne_zero n (show evaluator x.val a ≠ 0 from x.property))).mpr
    have H := congrArg (ring (localize a x)) hc
    rw [map_mul,map_pow] at H
    rw [← localize_image a x c,← localize_image a x a]
    exact H
  change Continuous (fun x : affineAway a => evaluator (localize a x) b)
  simp_rw [he]
  exact ((continuous_value c).comp continuous_subtype_val).div
    (((continuous_value a).comp continuous_subtype_val).pow n) fun x => pow_ne_zero n x.property

theorem local_chart_lift (i : Y ⟶ X) [IsOpenImmersion i] (j : Spec R ⟶ X) (x : AffinePoints R)
    (hx : ComplexPoints.chart j x ∈ Set.range (ComplexPoints.map i)) :
    ∃ (a : R) (_ : x ∈ affineAway a) (f : affineAway a → Points Y),
      Continuous f ∧ ∀ z, ComplexPoints.map i (f z) = ComplexPoints.chart j z.val := by
  obtain ⟨y,hy⟩ := hx
  let z := IsLocalRing.closedPoint ℂ
  have hz : sp (ring x) z ∈ j ⁻¹' Set.range i := by
    refine ⟨(show Spec CField ⟶ Y from y) z,?_⟩
    exact congrArg (fun t : Spec CField ⟶ X => t z) hy
  obtain ⟨_,⟨a,rfl⟩,ha,hs⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R := R)).isOpen_iff.mp
      (i.isOpenEmbedding.isOpen_range.preimage j.continuous) _ hz
  have hx : x ∈ affineAway a := fun h =>
    (PrimeSpectrum.mem_basicOpen a _).mp ha ((closed_preimage (ring x) a).mpr h)
  let v : Spec (.of (Localization.Away a)) ⟶ Spec R := sp (algebraMap R (Localization.Away a))
  have hr : Set.range (v ≫ j) ⊆ Set.range i := by
    rintro _ ⟨w,rfl⟩
    apply hs (a := v w)
    change v w ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a)]
    exact ⟨w,rfl⟩
  let k := IsOpenImmersion.lift i (v ≫ j) hr
  refine ⟨a,hx,ComplexPoints.chart k ∘ localize a,
    (continuous_chart k).comp (continuous_localize a),?_⟩
  intro t
  change (Spec.map (localize a t) ≫ k) ≫ i = Spec.map t.val ≫ j
  rw [Category.assoc,IsOpenImmersion.lift_fac,← Category.assoc]
  exact congrArg (fun w : Spec CField ⟶ Spec R => w ≫ j)
    ((sp_comp (algebraMap R (Localization.Away a)) (ring (localize a t))).trans
      (congrArg sp (RingHom.ext (localize_image a t))))

theorem open_embedding (i : Y ⟶ X) [IsOpenImmersion i] :
    IsOpenEmbedding (ComplexPoints.map i) := by
  have hi : Function.Injective (ComplexPoints.map i) := fun _ _ h => (cancel_mono i).mp h
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (ComplexPoints.map i).continuous hi ?_
  intro W hw
  apply open_chart_iff.mpr
  intro R j
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y,hy,he⟩
  obtain ⟨a,ha,f,hf,he'⟩ := local_chart_lift i j x ⟨y,he⟩
  refine Filter.mem_of_superset (((affineAway_open a).isOpenMap_subtype_val _
    (hw.preimage hf)).mem_nhds ?_) ?_
  · refine ⟨⟨x,ha⟩,?_,rfl⟩
    change f ⟨x,ha⟩ ∈ W
    rwa [hi ((he' ⟨x,ha⟩).trans he.symm)]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨f z,hz,he' z⟩

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
