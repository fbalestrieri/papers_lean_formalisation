import ConjectureE.BrauerGeometry.MinorsOpen

/-! # The incidence centre avoids all distinct configurations -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.BrauerGeometry.Incidence
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]
variable {σ : Type} (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    {m : ℕ} (j : Fin m)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "Q₀" => globalQuotient p (i := i) G
local notation "q" => quotientStructure p (i := i) G
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "g" => graphInChart p j q (Scheme.Opens.ι W) (rfl : (Scheme.Opens.ι W) ≫ q = C)
local notation "A₀" => g ≫ productMap q p (Scheme.Opens.ι W)
local notation "p₀" => closureParameter q p (Scheme.Opens.ι W) g
local notation "b" => markedConfigurationMap p (i := i) j

theorem parameter_finite : IsFinite (p₀) :=
  markedClosure_finite p j q (W).ι rfl (𝟙 _) (Category.id_comp _) (Category.comp_id _)

theorem over_configuration : IsPullback (A₀).toImage (b) (p₀) (W).ι := by
  simpa only [graphInChart_parameter] using closure_over_configuration q p (W).ι g

theorem rank (x : (W).toScheme) : (b).finrank x = m :=
  (globalConfiguration_finrank p (i := i) j x).trans (Fintype.card_fin m)

/-- The centre consists of the minors of the closure of the marked graph
on the symmetric quotient itself. -/
def centre : (Q₀).IdealSheafData :=
  letI := LocallyOfFiniteType.isLocallyNoetherian q
  letI := parameter_finite p i j
  Minors.sheaf (p₀) m

theorem avoid : W ≤ (centre p i j).support.compl := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian q
  haveI := parameter_finite p i j
  haveI : Etale (b) := (globalConfiguration_finite_etale p (i := i) j).2
  have h := Minors.avoid (p₀) (over_configuration p i j) (rank p i j)
  rwa [Scheme.Opens.opensRange_ι] at h
end
end ConjectureE.BrauerGeometry.Incidence
