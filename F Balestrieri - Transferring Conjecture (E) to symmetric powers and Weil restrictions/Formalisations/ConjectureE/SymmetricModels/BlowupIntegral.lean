import ConjectureE.SymmetricModels.BlowupCartier
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Geometric integrality of blow-ups away from the generic point -/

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

theorem integral [IsIntegral X] (I : X.IdealSheafData)
    (h : Nonempty (Scheme.Opens.toScheme I.support.compl)) : IsIntegral I.blowUp := by
  let W : X.Opens := I.support.compl
  haveI := isIntegral_of_isOpenImmersion W.ι
  haveI := blowUp.isIso_π_restrict_compl_support I
  haveI : IsIntegral (Scheme.Opens.toScheme (I.comap I.blowUpπ).support.compl) := by
    rw [support_comap]
    exact IsIntegral.of_isIso (inv (I.blowUpπ ∣_ W))
  exact of_cartier _ (blowUp.isInvertible_comap_π I)

theorem preimage_nonempty (I : X.IdealSheafData)
    (h : Nonempty (Scheme.Opens.toScheme I.support.compl)) (f : Y ⟶ X) [Surjective f] :
    Nonempty (Scheme.Opens.toScheme (I.comap f).support.compl) := by
  rw [support_comap]
  obtain ⟨x,hx⟩ := h.some
  obtain ⟨y,rfl⟩ := f.surjective x
  exact ⟨⟨y,hx⟩⟩

theorem geometric (p : X ⟶ Spec (.of k)) [GeometricallyIntegral p]
    (I : X.IdealSheafData) (h : Nonempty (Scheme.Opens.toScheme I.support.compl)) :
    GeometricallyIntegral (I.blowUpπ ≫ p) := by
  constructor
  intro L _ b Y u v sq
  haveI : Surjective b := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim ..⟩⟩
  haveI : Flat b := by
    letI : Algebra k L := (Spec.preimage b).hom.toAlgebra
    rw [← Spec.map_preimage b]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let d := pullback.fst p b
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) L b
  haveI := integral (I.comap d) (preimage_nonempty I h d)
  let q := (isPullback_blowUpMap d I).paste_vert (IsPullback.of_hasPullback p b)
  exact IsIntegral.of_isIso (q.isoIsPullback _ _ sq).hom

end
end ConjectureE.BrauerGeometry.Blowup
