import Transfer.BirationalUniversal
import Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineTheorem36
import Hironaka.Resolution.Algebraic.Kol07.IsoRestrict

/-! # Principalization by a universal Chow isomorphism -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open Hironaka.Sequence Hironaka.Resolution TopologicalSpace

theorem nonzero [IrreducibleSpace X] (I : X.IdealSheafData)
    (x : X) (hx : x ∉ I.support) : I.IsNonzeroEverywhere := by
  apply (isNonzeroEverywhere_iff_irreducibleComponents I).mpr
  rw [irreducibleComponents_eq_singleton]
  rintro _ rfl η hη he
  have hm : η ∈ I.support := by
    refine (mem_support_iff_stalkIdeal_le_maximalIdeal I η).mpr ?_
    rw [he]
    exact bot_le
  apply hx
  have h := closure_minimal (Set.singleton_subset_iff.mpr hm) I.support.isClosed
  rw [hη.def] at h
  exact h trivial

/-- A nonzero ideal on a smooth projective geometrically integral variety
in characteristic zero can be made invertible along a proper envelope
which induces an isomorphism on Chow groups after every base change. -/
theorem principalize [CharZero k] (p : X ⟶ space k) (hp : Variety p)
    (I : X.IdealSheafData) (x : X) (hx : x ∉ I.support) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X), Variety (f ≫ p) ∧ Universal f ∧
      (I.comap f).IsInvertible ∧ IsIso (f ∣_ I.support.compl) := by
  haveI := hp.integral
  haveI := hp.smooth
  haveI := hp.proper
  let A : AlgScheme k := MorphismProperty.Over.mk ⊤ p ⟨inferInstance,inferInstance⟩
  let D : Triple k := ⟨A,SmoothDimension.global_dimension p,I,nonzero I x hx,
    Scheme.DivisorFamily.empty X,isSnc_empty_of_smooth p⟩
  let B : Scheme.BlowUpSequence X := BP D
  let U : X.Opens := I.support.compl
  have h : IsIso (B.composite ∣_ U) := by
    apply isIso_composite_restrict_of_centers_disjoint
    intro i
    exact Set.disjoint_left.mpr fun _ hz h' => h'
      (stageMap_mem_support_of_mem_center_BP D (by change IsEmpty PEmpty; infer_instance) i hz)
  let z := inv (B.composite ∣_ U) ⟨x,hx⟩
  obtain ⟨hf,hu⟩ := smooth_blowUpSequence p hp B (BP_isSmooth D) z.1
  exact ⟨_,B.composite,hf,hu,isInvertible_comap_composite_BP D,h⟩

end
end ConjectureE.Transfer.Birational
