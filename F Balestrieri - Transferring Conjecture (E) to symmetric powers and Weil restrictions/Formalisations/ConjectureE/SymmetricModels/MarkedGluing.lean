import ConjectureE.SymmetricModels.BlowupIntegral
import ConjectureE.BrauerGeometry.QuotientSmooth
import ConjectureE.BrauerGeometry.BlowUpProjective

/-! # Constructing a marked resolution by two projective blow-ups -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.BrauerGeometry.Blowup
open Scheme.IdealSheafData
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer GeometricModels
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]
theorem lift_open (f : Y ⟶ X) (W : X.Opens) [IsIso (f ∣_ W)]
    (a : U ⟶ X) [IsOpenImmersion a] (h : Set.range a ⊆ W) :
    ∃ b : U ⟶ Y, IsOpenImmersion b ∧ b ≫ f = a := by
  let c := IsOpenImmersion.lift W.ι a (by rw [Scheme.Opens.range_ι]; exact h)
  have hc : c ≫ W.ι = a := IsOpenImmersion.lift_fac ..
  haveI : IsOpenImmersion (c ≫ W.ι) := hc.symm ▸ ‹IsOpenImmersion a›
  haveI : IsOpenImmersion c := IsOpenImmersion.of_comp c W.ι
  refine ⟨c ≫ inv (f ∣_ W) ≫ (f ⁻¹ᵁ W).ι,inferInstance,?_⟩
  rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,hc]

theorem smooth_lift (q : X ⟶ Spec (.of k)) [IsProper q] (I : X.IdealSheafData)
    [IsIso (I.blowUpπ ∣_ q.smoothLocus)] (a : U ⟶ X) [IsOpenImmersion a] [Smooth (a ≫ q)] :
    ∃ b : U ⟶ I.blowUp, IsOpenImmersion b ∧ b ≫ I.blowUpπ = a := by
  apply lift_open I.blowUpπ q.smoothLocus a
  rintro _ ⟨x,rfl⟩
  change x ∈ a ⁻¹ᵁ q.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

variable {σ : Type} [NumberField k] (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    {m : ℕ} (j : Fin m)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "q" => quotientStructure p (i := i) G
local notation "C" => configurationStructure p (i := i) (Fin m)/-- The first blow-up flattens the marked finite correspondence, and
the second resolves the variety while preserving the configuration open. -/
theorem nonempty (hp : Variety p) (hw : Nonempty (W).toScheme)
    (strong : ∀ {Z : Scheme.{0}} (t : Z ⟶ Spec (.of k)) [IsProper t] [IsIntegral Z],
      ∃ I : Z.IdealSheafData, Smooth (I.blowUpπ ≫ t) ∧ IsIso (I.blowUpπ ∣_ t.smoothLocus) ∧
        Nonempty (Scheme.Opens.toScheme I.support.compl))
    (J : (globalQuotient p (i := i) G).IdealSheafData)
    (avoid : W ≤ J.support.compl)
    (flat : ∀ {Z : Scheme.{0}} (s : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsProper s]
      (o : (W).toScheme ⟶ Z) [IsOpenImmersion o] (ho : o ≫ s = C) (r : Z ⟶ J.blowUp),
      r ≫ J.blowUpπ ≫ q = s → o ≫ r ≫ J.blowUpπ = (W).ι →
      Flat (closureParameter s p o (graphInChart p j s o ho))) :
    Nonempty (MarkedResolution p i j) := by
  haveI := Quotient.integral p i m hp
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hj : Nonempty (Scheme.Opens.toScheme J.support.compl) :=
    ⟨⟨hw.some.val,avoid hw.some.property⟩⟩
  haveI := integral J hj
  haveI := geometric q J hj
  have hproj := BlowUp.projective q (Quotient.projective p i m) J
  let t := J.blowUpπ ≫ q
  haveI : IsProper t := ProjectiveOver.proper _ hproj
  haveI := blowUp.isIso_π_restrict_compl_support J
  obtain ⟨a,ha,e⟩ := lift_open J.blowUpπ J.support.compl (W).ι
    (by rw [Scheme.Opens.range_ι]; exact avoid)
  have he : a ≫ t = C := by unfold t; rw [← Category.assoc,e]
  haveI : Smooth (a ≫ t) := he.symm ▸ Quotient.smooth p i m hp
  obtain ⟨I,hs,hi,hk⟩ := strong t
  obtain ⟨b,hb,hb'⟩ := smooth_lift t I a
  let s := I.blowUpπ ≫ t
  have hv : Variety s := ⟨hs,BlowUp.projective t hproj I,geometric t I hk⟩
  haveI := hv.integral s
  haveI := hv.proper s
  have hbs : b ≫ s = C := (Category.assoc b I.blowUpπ t).symm.trans (by rw [hb',he])
  have ha' : b ≫ I.blowUpπ ≫ J.blowUpπ = (W).ι := by rw [← Category.assoc,hb',e]
  refine ⟨{ Y := I.blowUp
            s := s
            variety := hv
            o := b
            ho := hbs
            π := I.blowUpπ ≫ J.blowUpπ
            hπ := Category.assoc _ _ _
            agrees := ha'
            flat := flat s b hbs I.blowUpπ rfl ha' }⟩
end
end ConjectureE.BrauerGeometry.Blowup
