import Transfer.ReconstructionConclusion

/-! # The hypotheses on the birational model in Theorem 1.2

An integral smooth projective model Y in the statement automatically
inherits geometric integrality from its common open with the symmetric
power. No geometric hypothesis on Y has to be checked separately.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}
    [IsIntegral Y]

theorem CommonOpen.geometricallyIntegral (C : CommonOpen p q)
    (hp : Variety p) [LocallyOfFiniteType q] : GeometricallyIntegral q := by
  obtain ⟨U,hU,j,i,hj,hi,h⟩ := C
  haveI := hp.geometricallyIntegral
  haveI := CurveMap.open_dominant_map i
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : GeometricallyIntegral (i ≫ q) := h ▸ BrauerGeometry.Trace.integral_open j
  exact CurveMap.geometric_descends q i

variable [NumberField k] {m : ℕ}

/-- The smooth projective variety Y in the theorem need only be
integral over k before imposing the birationality hypothesis. -/
theorem variety_of_symmetric_model (hp : Variety p)
    [Smooth q] (hq : ProjectiveOver q) (model : SymmetricModel p m q) : Variety q := by
  refine ⟨inferInstance,hq,?_⟩
  rcases model.cases hp with C | ⟨hm,dim,d,i,hi,_,U,hU,j,a,hj,ha,h⟩
  · exact C.geometricallyIntegral hp
  haveI := hp.proper p
  haveI := nontrivial_of_positive dim
  let l : Fin m := ⟨0,by omega⟩
  obtain ⟨M⟩ := resolution_of_positive (i := i) l hp hm
  have C : CommonOpen M.s q := ⟨U,hU,j ≫ M.o,a,inferInstance,ha,by rw [Category.assoc,M.ho,h]⟩
  exact C.geometricallyIntegral M.variety

/-- Theorem 1.2 phrased using the automatic geometric integrality of Y.
Projectivity also supplies the properness required by the Chow groups. -/
theorem theorem_1_2_of_integral (hp : Variety p)
    (hE : letI := hp.proper p; ExactAfter p) (fin : FiniteOverExtensions p)
    [Smooth q] (hq : ProjectiveOver q) (model : SymmetricModel p m q) :
    letI := hq.proper q
    ExactAfter q := by
  haveI := hp.proper p
  haveI := hq.proper q
  have hm : 1 ≤ m := model.elim (fun h => h.1.ge) (fun h => le_trans (by decide : 1 ≤ 2) h.1)
  exact theorem_1_2 p hp hE fin m hm Y q (variety_of_symmetric_model hp hq model) model

end
end ConjectureE.Transfer
