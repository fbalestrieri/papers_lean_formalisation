import ConjectureE.GeometricCohomology.Jets.SchemeGerms

/-! # An intrinsic analytic atlas on complex points -/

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

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {p : X ⟶ Spec CField}

/-- Both directions of a holomorphic coordinate germ. The inverse is tested
on holomorphic parametrisations, allowing it to be used on overlaps of
different affine charts. -/
structure ChartAt (C : OpenPartialHomeomorph E (Pt p)) (x : E) : Prop where
  mem : x ∈ C.source
  regular : Holomorphic (morphism ∘ C) x
  inverse : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : V → Pt p} {v : V},
    Holomorphic (morphism ∘ g) v → g v = C x → AnalyticAt ℂ (C.symm ∘ g) v

def ChartOn (C : OpenPartialHomeomorph E (Pt p)) : Prop :=
  ∀ x ∈ C.source, ChartAt C x

namespace ChartAt
variable {C : OpenPartialHomeomorph E (Pt p)} {x : E}

theorem restr (hc : ChartAt C x) (s : Set E) (ho : IsOpen s) (hx : x ∈ s) :
    ChartAt (C.restrOpen s ho) x := ⟨⟨hc.mem,hx⟩,hc.regular,hc.inverse⟩

end ChartAt

namespace ChartOn
variable {C : OpenPartialHomeomorph E (Pt p)} {D : OpenPartialHomeomorph F (Pt p)}

theorem transition (hc : ChartOn C) (hd : ChartOn D) (x : E)
    (hx : x ∈ C.source) (hy : C x ∈ D.target) : AnalyticAt ℂ (D.symm ∘ C) x :=
  (hd _ (D.map_target hy)).inverse (hc _ hx).regular (D.right_inv hy).symm

end ChartOn

variable {m : ℕ} {C : OpenPartialHomeomorph (Fin m → ℂ) (Pt p)} {x : Fin m → ℂ}

/-- For the inverse direction it suffices to find algebraic coordinates
on any affine chart after applying a morphism. -/
theorem chart_coordinates (j : X ⟶ Y)
    (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i] (t : Fin m → A)
    (hm : x ∈ C.source) (h : Holomorphic (morphism ∘ C) x)
    (he : ∀ᶠ z in 𝓝 x, ∃ e : A →+* ℂ, morphism (C z) ≫ j = sp e ≫ i ∧ e ∘ t = z) :
    ChartAt C x := by
  refine ⟨hm,h,?_⟩
  intro V _ _ g v hg hv
  obtain ⟨a,ha,_⟩ := he.self_of_nhds
  have hc : ContinuousAt g v := hg.continuousAt_over rfl
  have ht : Tendsto (C.symm ∘ g) (𝓝 v) (𝓝 x) := by
    have H := C.symm.continuousAt (show g v ∈ C.target by rw [hv]; exact C.map_source hm)
    have H' := (H.comp hc).tendsto
    rw [Function.comp_apply,hv,C.left_inv hm] at H'
    exact H'
  obtain ⟨u,hu,hu'⟩ := (hg.post j).in_chart i ⟨sp a,by simp only [Function.comp_apply,hv,ha]⟩
  have hA : AnalyticAt ℂ (fun z => u z ∘ t) v := AnalyticAt.pi fun b => hu' (t b)
  refine hA.congr ?_
  have hG : g v ∈ C.target := hv.symm ▸ C.map_source hm
  filter_upwards [ht.eventually he,hu,hc.eventually (C.open_target.eventually_mem hG)]
    with z hz hz' hgz
  obtain ⟨b,hb,hb'⟩ := hz
  simp only [Function.comp_apply,C.right_inv hgz] at hb hz'
  have eq := sp_inj ((cancel_mono i).mp (hz'.symm.trans hb))
  exact (congrArg (fun w : A →+* ℂ => w ∘ t) eq).trans hb'

theorem affine_chart (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (t : Fin m → A)
    (e : (Fin m → ℂ) → A →+* ℂ) (hm : x ∈ C.source)
    (ha : ∀ a : A, AnalyticAt ℂ (fun z => e z a) x)
    (he : ∀ᶠ z in 𝓝 x, morphism (C z) = sp (e z) ≫ i ∧ e z ∘ t = z) :
    ChartAt C x := by
  apply chart_coordinates (𝟙 X) i t hm
  · exact ⟨.of A,i,e,he.mono fun _ hz => hz.1,ha⟩
  · exact he.mono fun z hz => ⟨e z,(Category.comp_id _).trans hz.1,hz.2⟩

theorem parameter_analytic {r : ℕ} (l : Fin (r+1)) :
    ChartOn (parameterHomeo l) := by
  intro x hx
  refine affine_chart (parameterChart ℂ l) MvPolynomial.X MvPolynomial.eval hx
    (fun a => holomorphic_eval a x) (Eventually.of_forall fun z => ?_)
  exact ⟨parameter_eq l z,funext (MvPolynomial.eval_X (f := z))⟩

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
