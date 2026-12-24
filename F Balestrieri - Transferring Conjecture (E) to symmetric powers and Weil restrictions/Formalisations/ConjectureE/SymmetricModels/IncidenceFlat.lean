import ConjectureE.SymmetricModels.IncidenceComparison
import ConjectureE.SymmetricModels.MarkedGluing
import ConjectureE.BrauerGeometry.MinorsFlat

/-! # Flatness of the marked closure on any model resolving the incidence centre -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.BrauerGeometry.Incidence
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 15000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]
variable {σ : Type} [NumberField k] (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    {m : ℕ} (j : Fin m)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "q" => quotientStructure p (i := i) G
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "g" => graphInChart p j q (Scheme.Opens.ι W) (rfl : (Scheme.Opens.ι W) ≫ q = C)
local notation "A₀" => g ≫ productMap q p (Scheme.Opens.ι W)
local notation "p₀" => closureParameter q p (Scheme.Opens.ι W) g
local notation "b" => markedConfigurationMap p (i := i) j

local notation "J" => centre p i j

theorem flat (hp : Variety p) (hw : Nonempty (W).toScheme)
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsProper s]
    (o : (W).toScheme ⟶ Y) [IsOpenImmersion o] (ho : o ≫ s = C)
    (r : Y ⟶ (J).blowUp) (hr : r ≫ (J).blowUpπ ≫ q = s) (ha : o ≫ r ≫ (J).blowUpπ = (W).ι) :
    Flat (closureParameter s p o (graphInChart p j s o ho)) := by
  let t := r ≫ (J).blowUpπ
  have ht : t ≫ q = s := (Category.assoc _ _ _).trans hr
  let f := graphInChart p j s o ho ≫ productMap s p o
  haveI := Quotient.integral p i m hp
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton q
  haveI := LocallyOfFiniteType.isLocallyNoetherian q
  haveI := LocallyOfFiniteType.isLocallyNoetherian s
  haveI : Flat (b) := (Etale.iff_flat_and_formallyUnramified.mp
    (globalConfiguration_finite_etale p (i := i) j).2).1
  have sq : IsPullback f.toImage (b) (closureParameter s p o (graphInChart p j s o ho)) o := by
    simpa only [graphInChart_parameter] using
      closure_over_configuration s p o (graphInChart p j s o ho)
  obtain ⟨c,hc,hi,hd⟩ := comparison s p q t ht f (A₀)
    (by simp only [f,Category.assoc,productMap_fst,productMap_fst_assoc,
      graphInChart_parameter_assoc,show o ≫ t = _ from ha])
    (by simp only [f,Category.assoc,productMap_snd,graphInChart_evaluation])
  exact @Minors.flat _ _ m _ _ _ _ inferInstance inferInstance inferInstance inferInstance hw
    (p₀) (parameter_finite p i j) (A₀).toImage (b) (W).ι inferInstance inferInstance
    (over_configuration p i j) (rank p i j)
    (closureParameter s p o (graphInChart p j s o ho))
    (markedClosure_finite p j s o ho t ht ha) f.toImage (image_dominant f)
    o inferInstance sq r ha c hc hi hd

/-- Strong resolution on the first blow-up suffices to produce the marked model. -/
theorem nonempty (hp : Variety p) (hw : Nonempty (W).toScheme)
    (strong : ∀ {Z : Scheme.{0}} (t : Z ⟶ Spec (.of k)) [IsProper t] [IsIntegral Z],
      ∃ I : Z.IdealSheafData, Smooth (I.blowUpπ ≫ t) ∧ IsIso (I.blowUpπ ∣_ t.smoothLocus) ∧
        Nonempty (Scheme.Opens.toScheme I.support.compl)) :
    Nonempty (GeometricModels.MarkedResolution p i j) :=
  Blowup.nonempty p i j hp hw strong (centre p i j) (avoid p i j) (flat p i j hp hw)
end
end ConjectureE.BrauerGeometry.Incidence
