import ConjectureE.GeometricCohomology.Restriction.HyperplaneRetraction
import ConjectureE.GeometricCohomology.Restriction.AnalyticCut

/-! # Holomorphic arcs in the analytic space of a scheme -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

def arcs (p : X ⟶ Spec CField) : Arcs (Pt p) where
  good f z := ∀ᶠ w in 𝓝 z, Holomorphic (morphism ∘ f) w
  cont h := h.self_of_nhds.continuousAt_over rfl
  nearby h := eventually_eventually_nhds.mpr h
  congr h he := by
    filter_upwards [h,eventually_eventually_nhds.mpr he] with w hw hw'
    exact hw.congr (hw'.mono fun _ hz => congrArg morphism hz)

theorem arcs_chart {e : OpenPartialHomeomorph (Vec m) (Pt p)} (h : ChartOn e) :
    Chart (arcs p) e := by
  constructor
  · intro x hx
    refine ⟨e.continuousAt hx,?_⟩
    rintro c z hc rfl
    change AnalyticAt ℂ c z at hc
    change ∀ᶠ w in 𝓝 z, Holomorphic _ w
    filter_upwards [hc.eventually_analyticAt,hc.continuousAt.eventually
      (e.open_source.eventually_mem hx)] with w hw hm
    exact (h _ hm).regular.comp hw rfl
  intro x hx
  refine ⟨e.symm.continuousAt hx,?_⟩
  rintro c z hc rfl
  change ∀ᶠ w in 𝓝 z, Holomorphic _ w at hc
  exact (h _ (e.map_target hx)).inverse hc.self_of_nhds (e.right_inv hx).symm

theorem modelled (p : X ⟶ Spec CField) (m : ℕ) [SmoothOfRelativeDimension m p] :
    Modelled (arcs p) m := by
  intro x
  obtain ⟨e,h,hx⟩ := smooth_chart (m := m) x
  exact ⟨e,arcs_chart h,hx⟩

def arrow (i : Y ⟶ X) (hi : i ≫ p = q) : Cartan.Arrow (arcs q) (arcs p) where
  map := overMap i hi
  hol _ := ⟨(overMap_continuous i hi).continuousAt,fun hc _ => by
    exact (show ∀ᶠ w in 𝓝 _, Holomorphic _ w from hc).mono fun _ hw => hw.post i⟩

theorem hol_of_closed (i : Y ⟶ X) [IsClosedImmersion i]
    {f : ℂ → (Spec CField ⟶ Y)} {z : ℂ} (h : Holomorphic (fun w => f w ≫ i) z) :
    Holomorphic f z := by
  obtain ⟨R,j,g,hg,ha⟩ := h
  let W := pullback i j
  let a := W.isoSpec.inv ≫ pullback.fst i j
  let b := W.isoSpec.inv ≫ pullback.snd i j
  let u := (Spec.preimage b).hom
  have hu : sp u = b := Spec.map_preimage _
  have hs : Function.Surjective u := Disc.spec_surjective _
  have H (w : ℂ) (hw : f w ≫ i = sp (g w) ≫ j) :
      ∃ l : _ →+* ℂ, sp l ≫ a = f w ∧ l.comp u = g w := by
    let x := pullback.lift _ _ hw
    obtain ⟨l,hl⟩ := sp_surjective (x ≫ W.isoSpec.hom)
    have hx : sp l ≫ W.isoSpec.inv = x := by rw [hl,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    refine ⟨l,?_,sp_inj ?_⟩
    · rw [← Category.assoc,hx,pullback.lift_fst]
    rw [← sp_comp,hu]
    change sp l ≫ W.isoSpec.inv ≫ pullback.snd i j = _
    rw [← Category.assoc,hx,pullback.lift_snd]
  have H' (w : ℂ) : ∃ l : _ →+* ℂ, f w ≫ i = sp (g w) ≫ j →
      sp l ≫ a = f w ∧ l.comp u = g w := by
    by_cases hw : f w ≫ i = sp (g w) ≫ j
    · obtain ⟨l,hl⟩ := H w hw
      exact ⟨l,fun _ => hl⟩
    exact ⟨(H z hg.self_of_nhds).choose,fun e => (hw e).elim⟩
  choose l hl using H'
  refine ⟨_,a,l,hg.mono fun w hw => (hl _ hw).1.symm,?_⟩
  intro t
  obtain ⟨c,rfl⟩ := hs t
  exact (ha c).congr (hg.mono fun w hw => DFunLike.congr_fun (hl _ hw).2.symm c)

theorem embedded (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = q) :
    Embedded (arrow i hi) := by
  refine ⟨(closed_embedding_over i hi).isEmbedding,?_⟩
  intro c z h
  change ∀ᶠ w in 𝓝 z, Holomorphic _ w at h
  exact h.mono fun _ hw => hol_of_closed i hw
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
