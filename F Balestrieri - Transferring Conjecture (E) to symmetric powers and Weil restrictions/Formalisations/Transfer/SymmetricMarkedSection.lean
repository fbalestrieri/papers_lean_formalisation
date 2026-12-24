import Transfer.SymmetricTupleSection
import Transfer.SymmetricLabelSquare
import ConjectureE.BrauerGeometry.TraceStableExtension

/-! # The marked graph under a closed embedding of the original variety -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.GeometricModels

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X T : Scheme.{0}} {k : Type} [Field k]
open Symmetric EtaleBrauer NumberField ProjectiveQuotient AuxiliaryIncidence
attribute [local instance] MvPolynomial.gradedAlgebra
variable [NumberField k] {p : X ⟶ space k} [IsProper p] {σ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {m : ℕ} {l : Fin m}

open BrauerGeometry.Trace BrauerGeometry.Trace.Tuple

variable {τ : Type} {r : T ⟶ space k} [IsProper r]
    {j : T ⟶ Proj (MvPolynomial.homogeneousSubmodule τ k)} [IsClosedImmersion j]
    (M : MarkedResolution p i l) (N : MarkedResolution r j l)
    (hp : Variety p) (hr : Variety r)
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "W'" => globalConfiguration r (i := j) (Fin m)
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "C'" => configurationStructure r (i := j) (Fin m)
variable (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme)
    (hw' : Nonempty (globalConfiguration r (i := j) (Fin m)).toScheme)
local notation "D" => Symmetric.Atlas.system p M hp hw
local notation "D'" => Symmetric.Atlas.system r N hr hw'

local notation "P" => markedConfigurationMap p (i := i) l
local notation "P'" => markedConfigurationMap r (i := j) l
local notation "E₁" => configurationEvaluation p (i := i) l
local notation "E₂" => configurationEvaluation r (i := j) l

private theorem ordered_marks (j : Fin m) :
    ∃ x : (D).U ⟶ ((ProjectiveQuotient.projection p (i := i) l) ⁻¹ᵁ
        globalConfiguration p (i := i) (Fin m)).toScheme,
      x ≫ markedConfigurationMap p (i := i) l = (D).q ∧
      x ≫ configurationEvaluation p (i := i) l = (D).j ≫ (D).π j := by
  let A := Symmetric.Atlas.system p M hp hw
  obtain ⟨hs,hi,_⟩ := positive_configuration M hp hw
  haveI : IsReduced A.U := BrauerGeometry.Image.reduced_smooth (A.q ≫ C)
  let u := Symmetric.Atlas.mark p (i := i) l
  have hu : u ≫ markedConfigurationMap p l = A.q := Symmetric.Atlas.mark_over p l
  have hv : u ≫ configurationEvaluation p l = A.j ≫ A.π l := by
    unfold u configurationEvaluation
    rw [← Category.assoc,Symmetric.Atlas.mark_ι,Category.assoc]
    rfl
  refine ⟨A.action (Equiv.swap l j) ≫ u,?_,?_⟩
  · rw [Category.assoc,hu,A.action_q]
  rw [Category.assoc,hv,A.action_eval,Equiv.swap_apply_left]

theorem projected_configuration (v : T ⟶ X) (hv : v ≫ p = r)
    (e : X ⟶ T) (he : e ≫ v = 𝟙 X) :
    ∃ (B : Scheme.{0}) (u : B ⟶ (W').toScheme) (_ : IsOpenImmersion u)
      (f : B ⟶ (W).toScheme) (a : (W).toScheme ⟶ B) (b : (D).U ⟶ (D').U),
      f ≫ C = u ≫ C' ∧ a ≫ f = 𝟙 _ ∧
        b ≫ (D').q = (D).q ≫ a ≫ u ∧ Projects D D' e (𝟙 _) b := by
  obtain ⟨hs,hi,_⟩ := positive_configuration M hp hw
  obtain ⟨ht,hj,_⟩ := positive_configuration N hr hw'
  have eh : e ≫ r = p := by rw [← hv,← Category.assoc,he,Category.id_comp]
  obtain ⟨f,a,b,hf,ha,hb,hc⟩ := retraction D' D v hv e he eh
  exact ⟨_,(good D' D v hv).ι,inferInstance,f,a,b,hf,ha,hb,hc⟩

omit [IsProper p] [NumberField k] in
theorem evaluation_determines :
    Determines P E₁ := by
  intro Z a b h g
  haveI := configurationGraph_mono p (i := i) l
  apply (cancel_mono (configurationGraph p (i := i) l)).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,configurationGraph,pullback.lift_fst,h]
  rw [Category.assoc,Category.assoc,configurationGraph,pullback.lift_snd,g]

/-- Every label is carried to the same label after applying an
embedding to the ordered tuple. This identifies the entire marked
cover with the pullback of the new one. -/
theorem evaluation_square (e : X ⟶ T) [Mono e] (he : e ≫ r = p)
    (a : (W).toScheme ⟶ (W').toScheme) (ha : a ≫ C' = C)
    (b : (D).U ⟶ (D').U) (hb : b ≫ (D').q = (D).q ≫ a)
    (hpj : Projects D D' e (𝟙 _) b) :
    ∃ c, IsPullback c P P' a ∧ c ≫ E₂ = E₁ ≫ e := by
  obtain ⟨hs,_,_⟩ := positive_configuration M hp hw
  obtain ⟨h₁,h₂⟩ := globalConfiguration_finite_etale p (i := i) l
  obtain ⟨h₃,h₄⟩ := globalConfiguration_finite_etale r (i := j) l
  choose x hx vx using ordered_marks M hp hw
  choose y hy vy using ordered_marks N hr hw'
  have dh : Determines P (E₁ ≫ e) := by
    intro Z f g h h'
    exact evaluation_determines f g h ((cancel_mono e).mp (by rwa [Category.assoc,Category.assoc]))
  have hpt : (E₁ ≫ e) ≫ r = P ≫ C := by
    rw [Category.assoc,he,configurationEvaluation_over]
  have hrt : pullback.fst P' a ≫ E₂ ≫ r = pullback.snd P' a ≫ C := by
    rw [configurationEvaluation_over,← Category.assoc,pullback.condition,Category.assoc,ha]
  refine square_of_labels (m := m) (D).q P P'
    (fun z => (globalConfiguration_finrank p l z).trans (Fintype.card_fin m))
    (fun z => (globalConfiguration_finrank r l z).trans (Fintype.card_fin m))
    a C r _ _ dh evaluation_determines hpt hrt x (fun l => b ≫ y l) hx ?_ ?_ ?_
  · intro l
    rw [Category.assoc,hy,hb]
  · intro l
    change x l ≫ E₁ ≫ e = (b ≫ y l) ≫ E₂
    rw [← Category.assoc,vx,Category.assoc b,vy,hpj.2 l,Category.id_comp,Category.assoc]
  intro L _ z l l' h
  apply (D).injective z
  apply (cancel_mono e).mp
  simpa only [Category.assoc,← reassoc_of% vx] using h

end
end ConjectureE.GeometricModels
