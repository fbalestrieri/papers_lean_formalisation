import ConjectureE.GeometricCohomology.Jets.LocalTrace

/-! # Connected traces of Zariski opens in arbitrary smooth affine charts -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Metric

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem connected_inter {P : Polys m} (hp : P ≠ 0) {U : Set (Fin m → ℂ)} (hu : IsOpen U)
    (x : Fin m → ℂ) {R : ℝ} (hR : 0 < R)
    (i : ∀ z ∈ ball x R, MvPolynomial.eval z P ≠ 0 → z ∈ U) :
    IsPathConnected (ball x R ∩ U) := by
  let V := {z | MvPolynomial.eval z P ≠ 0}
  have hd : Dense V := by
    intro z
    rw [mem_closure_iff_frequently]
    intro hn
    exact hp (Connected.polynomial_identity (a := z)
      (hn.mono fun _ h => not_ne_iff.mp h))
  have ho : IsOpen V := isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun y => (holomorphic_eval P y).continuousAt) continuous_const
  have hc := Star.connected_inter ho hd.nonempty (fun z hz => ⟨P,hz,fun _ => id⟩) x hR
  apply (isOpen_ball.inter hu).isConnected_iff_isPathConnected.mp
  refine hc.isConnected.subset_closure (fun z hz => ⟨hz.1,i z hz.1 hz.2⟩) ?_
  intro z hz
  rw [mem_closure_iff_nhds]
  intro W hw
  obtain ⟨v,⟨hv,hv'⟩,hv''⟩ := mem_closure_iff_nhds.mp (hd z) _
    (inter_mem hw (isOpen_ball.mem_nhds hz.1))
  exact ⟨v,hv,hv',hv''⟩

theorem chart_trace [IsDomain A] [Algebra.IsStandardSmoothOfRelativeDimension m ℂ A]
    {U : Set (A →ₐ[ℂ] ℂ)} (hu : IsOpen U)
    (i : ∃ a : A, a ≠ 0 ∧ ∀ z : A →ₐ[ℂ] ℂ, z a ≠ 0 → z ∈ U)
    (x : A →ₐ[ℂ] ℂ) {W : Set (A →ₐ[ℂ] ℂ)} (hw : W ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPathConnected (V ∩ U) := by
  obtain ⟨a,ha,hi⟩ := i
  haveI := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m (R := ℂ) (S := A)
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  obtain ⟨C⟩ := frame_chart F x
  obtain ⟨P,hP,b,hb⟩ := divisor_relation (k := ℂ) F.t
    (by rw [Nat.card_fin]; exact Connected.standard_dimension (A := A) (m := m)) ha
  have ht := C.map.continuousAt C.mem
  rw [ContinuousAt,C.centre] at ht
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (C.map.open_source.mem_nhds C.mem) C.section_eq) (ht hw))
  let D := ball (coordinates F.t x) R
  let S := C.map.source ∩ C.map ⁻¹' U
  have hc : IsPathConnected (D ∩ S) := by
    apply connected_inter hP (C.map.continuousOn.isOpen_inter_preimage C.map.open_source hu)
      (coordinates F.t x) hR
    intro z hz hn
    refine ⟨(hr hz).1.1,hi _ ?_⟩
    intro he
    have H := congrArg (fun w => C.map z w) hb
    change (C.map z).comp (MvPolynomial.aeval (R := ℂ) F.t) P = _ at H
    rw [MvPolynomial.comp_aeval,MvPolynomial.aeval_eq_eval] at H
    change MvPolynomial.eval (coordinates F.t (C.map z)) P = C.map z (a * b) at H
    rw [show coordinates F.t (C.map z) = z from (hr hz).1.2,map_mul,he,zero_mul] at H
    exact hn H
  refine ⟨C.map '' D,?_,Set.image_subset_iff.mpr (fun z hz => (hr hz).2),?_⟩
  · have hh := C.map.image_mem_nhds C.mem (ball_mem_nhds _ hR)
    rwa [C.centre] at hh
  rw [← Set.image_inter_preimage]
  apply IsPathConnected.image' _ (C.map.continuousOn.mono (fun _ hz => (hr hz.1).1.1))
  convert hc using 1
  exact Set.ext fun z => ⟨fun hz => ⟨hz.1,(hr hz.1).1.1,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
