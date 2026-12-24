import Hironaka.Scheme.BlowUp.Glue.Trivial

/-! # Integrality from an integral open complement of an effective Cartier divisor -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.BrauerGeometry.Blowup
open Scheme.IdealSheafData
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

theorem basic_inclusion (I : X.IdealSheafData) (U : X.affineOpens)
    (a : Γ(X,U)) (ha : a ∈ I.ideal U) : X.basicOpen a ≤ I.support.compl := by
  intro x hx h
  have hxU : x ∈ U.1 := X.basicOpen_le a hx
  exact (X.mem_zeroLocus_iff _ _).mp ((mem_support_iff_of_mem hxU).mp h) a ha hx

theorem restrict_injective (I : X.IdealSheafData) (hI : I.IsInvertible)
    (U : X.Opens) : Function.Injective ((Scheme.Opens.ι I.support.compl).app U) := by
  let j := (Scheme.Opens.ι I.support.compl)
  intro s t e
  change j.app U s = j.app U t at e
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨V,hV,a,ha,g⟩ := hI x
  obtain ⟨b,hb,hx'⟩ := V.2.exists_basicOpen_le (V := U) ⟨x,hx⟩ hV
  let W := X.affineBasicOpen b
  obtain ⟨c,hc,g'⟩ := I.exists_regular_generator_affineBasicOpen V ha g b
  have hc' : c ∈ I.ideal W := by
    change c ∈ I.ideal (X.affineBasicOpen b)
    rw [g']
    exact Ideal.subset_span rfl
  have hh : X.basicOpen c ≤ j.opensRange := by
    unfold j
    rw [Scheme.Opens.opensRange_ι]
    exact basic_inclusion I W c hc'
  haveI := j.isIso_app (X.basicOpen c) hh
  have H := (ConcreteCategory.bijective_of_isIso (j.app (X.basicOpen c))).injective
  refine ⟨X.basicOpen b,hb,hx',?_⟩
  haveI := W.2.isLocalization_basicOpen c
  apply IsLocalization.injective Γ(X, X.basicOpen c) (Submonoid.powers_le.mpr hc)
  apply H
  change j.app _ (X.presheaf.map _ (X.presheaf.map _ s)) =
    j.app _ (X.presheaf.map _ (X.presheaf.map _ t))
  simp only [← ConcreteCategory.comp_apply,← Functor.map_comp,j.naturality]
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,e]

theorem of_cartier (I : X.IdealSheafData) (hI : I.IsInvertible)
    [IsIntegral (Scheme.Opens.toScheme I.support.compl)] : IsIntegral X := by
  let j := (Scheme.Opens.ι I.support.compl)
  refine ⟨Nonempty.map j inferInstance,?_⟩
  intro U _
  have H := restrict_injective I hI U
  haveI : Nonempty (j ⁻¹ᵁ U) := by
    by_contra hn
    have H0 : j ⁻¹ᵁ U = ⊥ :=
      le_bot_iff.mp fun y hy => (hn ⟨⟨y,hy⟩⟩).elim
    haveI : Subsingleton Γ((Scheme.Opens.toScheme I.support.compl), j ⁻¹ᵁ U) :=
      CommRingCat.subsingleton_of_isTerminal
        ((Scheme.Opens.toScheme I.support.compl).sheaf.isTerminalOfEqEmpty H0)
    exact not_subsingleton Γ(X,U) (Function.Injective.subsingleton H)
  exact Function.Injective.isDomain (j.app U).hom H

end
end ConjectureE.BrauerGeometry.Blowup
