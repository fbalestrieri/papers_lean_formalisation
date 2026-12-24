import ConjectureE.GeometricCohomology.Jets.Products

/-! # Holomorphic germs with values in a scheme -/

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

/-- A holomorphic germ into an algebraic scheme admits a local expression
in affine coordinates whose regular functions are holomorphic. -/
def Holomorphic (f : E → (Spec CField ⟶ X)) (x : E) : Prop :=
  ∃ (R : CommRingCat.{0}) (i : Spec R ⟶ X) (g : E → (R →+* ℂ)),
    (∀ᶠ z in 𝓝 x, f z = sp (g z) ≫ i) ∧ ∀ a : R, AnalyticAt ℂ (fun z => g z a) x

namespace Holomorphic

variable {f f' : E → (Spec CField ⟶ X)} {x : E} (h : Holomorphic f x)

include h

theorem congr (he : f =ᶠ[𝓝 x] f') : Holomorphic f' x := by
  obtain ⟨R,i,g,hg,ha⟩ := h
  exact ⟨R,i,g,(he.symm.and hg).mono fun _ hz => hz.1.trans hz.2,ha⟩

theorem post (i : X ⟶ Y) : Holomorphic (fun z => f z ≫ i) x := by
  obtain ⟨R,j,g,hg,ha⟩ := h
  exact ⟨R,j ≫ i,g,hg.mono fun z hz => by dsimp only; rw [hz,Category.assoc],ha⟩

theorem comp {g : F → E} {y : F} (hg : AnalyticAt ℂ g y) (hy : g y = x) :
    Holomorphic (f ∘ g) y := by
  subst x
  obtain ⟨R,i,u,hu,ha⟩ := h
  exact ⟨R,i,u ∘ g,hg.continuousAt.eventually hu,fun a => (ha a).comp hg⟩

theorem continuousAt :
    ContinuousAt (fun z => (show Points X from f z)) x := by
  obtain ⟨R,i,g,hg,ha⟩ := h
  let u (z) : AffinePoints R := CommRingCat.ofHom (g z)
  have hc : ContinuousAt u x :=
    affine_eval_embedding.isInducing.continuousAt_iff.mpr (continuousAt_pi.mpr
      fun a => (ha a).continuousAt)
  exact ((continuous_chart i).continuousAt.comp hc).congr (hg.mono fun _ hz => hz.symm)

theorem continuousAt_over {p : X ⟶ Spec CField} {g : E → Pt p} (he : f = morphism ∘ g) :
    ContinuousAt g x := by
  subst f
  exact IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h.continuousAt

theorem lift (i : Y ⟶ X) [IsOpenImmersion i] (hx : ∃ t, f x = t ≫ i) :
    ∃ k : E → (Spec CField ⟶ Y), Holomorphic k x ∧ ∀ᶠ z in 𝓝 x, f z = k z ≫ i := by
  obtain ⟨R,j,g,hg,ha⟩ := h
  obtain ⟨t,ht⟩ := hx
  let z := IsLocalRing.closedPoint ℂ
  have hz : sp (g x) z ∈ j ⁻¹' Set.range i := by
    refine ⟨t z,?_⟩
    exact congrArg (fun t : Spec CField ⟶ X => t z) (ht.symm.trans hg.self_of_nhds)
  obtain ⟨_,⟨a,rfl⟩,hm,hs⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R := R)).isOpen_iff.mp
      (i.isOpenEmbedding.isOpen_range.preimage j.continuous) _ hz
  have hx : g x a ≠ 0 := fun h =>
    (PrimeSpectrum.mem_basicOpen a _).mp hm ((Hypersurface.closed_preimage (g x) a).mpr h)
  let A := Localization.Away a
  let v : Spec (.of A) ⟶ Spec R := sp (algebraMap R A)
  have hr : Set.range (v ≫ j) ⊆ Set.range i := by
    rintro _ ⟨w,rfl⟩
    apply hs (a := v w)
    change v w ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a)]
    exact ⟨w,rfl⟩
  let k := IsOpenImmersion.lift i (v ≫ j) hr
  let u (z) : A →+* ℂ := if h : g z a ≠ 0 then
    IsLocalization.Away.lift _ (g := g z) (isUnit_iff_ne_zero.mpr h) else
    IsLocalization.Away.lift _ (g := g x) (isUnit_iff_ne_zero.mpr hx)
  have hu : ∀ᶠ z in 𝓝 x, ∀ b : R, u z (algebraMap R A b) = g z b := by
    filter_upwards [(ha a).continuousAt.tendsto.eventually_ne hx] with z hn b
    simp only [u,dif_pos hn]
    exact IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr hn) _
  refine ⟨fun z => sp (u z) ≫ k,⟨.of A,k,u,Eventually.of_forall fun _ => rfl,?_⟩,?_⟩
  · intro b
    obtain ⟨m,c,hc⟩ := IsLocalization.Away.surj a b
    refine ((ha c).div ((ha a).pow m) (pow_ne_zero _ hx)).congr ?_
    filter_upwards [hu,(ha a).continuousAt.tendsto.eventually_ne hx] with z hz hn
    apply ((eq_div_iff (pow_ne_zero m hn)).mpr ?_).symm
    dsimp only
    rw [← hz c,← hz a,← map_pow,← map_mul]
    exact congrArg (u z) hc
  · filter_upwards [hu,hg] with z hz he
    have hh : (u z).comp (algebraMap R A) = g z := RingHom.ext hz
    rw [Category.assoc,IsOpenImmersion.lift_fac,← Category.assoc,sp_comp,hh,he]

theorem in_chart (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (hx : ∃ t, f x = t ≫ i) :
    ∃ g : E → A →+* ℂ, (∀ᶠ z in 𝓝 x, f z = sp (g z) ≫ i) ∧
      ∀ a : A, AnalyticAt ℂ (fun z => g z a) x := by
  obtain ⟨k,⟨R,j,u,hu,ha⟩,he⟩ := h.lift i hx
  obtain ⟨b,hb⟩ := sp_surjective j
  refine ⟨fun z => (u z).comp b,?_,fun a => ha (b a)⟩
  filter_upwards [hu,he] with z hz ht
  rw [← sp_comp,hb,← hz,← ht]

end Holomorphic

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
