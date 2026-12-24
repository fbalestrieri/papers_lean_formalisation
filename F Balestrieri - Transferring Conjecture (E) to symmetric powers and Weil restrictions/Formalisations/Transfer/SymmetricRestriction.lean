import ConjectureE.Adelic.TraceModulo

/-! # Naturality of the trace of a finite flat diagram
This treats both restriction to an open and the canonical comparison of
the iterated extension of scalars with the direct extension. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle Adelic Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 290000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {X Y S T : Scheme.{0}} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}

/-- Cartesian comparison of traces after extension of the ground field.
The evaluation may also change by a morphism of the source varieties. -/
theorem trace_cartesian {s : S ⟶ Spec (.of k)} {r : T ⟶ Spec (.of k)}
    (D : FlatDiagram q r) (E : FlatDiagram s p) (e : X ⟶ T) (he : e ≫ r = p)
    (o : S ⟶ Y) (ho : o ≫ q = s) (d : E.source ⟶ D.source)
    (h : IsPullback d E.left D.left o) (hd : d ≫ D.right = E.right ≫ e)
    (b : Br (extended L r)) :
    brauerPullback (extendMap L s q o ho) ((D.extend L).trace b) =
      (E.extend L).trace (brauerPullback (extendMap L p r e he) b) := by
  let z := extendMap L s q o ho
  have sq := (extendMap_square L (D.left ≫ q) q D.left rfl).flip
  have cart : IsPullback (ZeroCycle.projection L (E.left ≫ s) ≫ d) (E.extend L).left
      D.left (z ≫ ZeroCycle.projection L q) := by
    unfold z
    rw [extendMap_fst]
    exact (extendMap_square L (E.left ≫ s) s E.left rfl).flip.paste_horiz h
  let u := sq.lift (ZeroCycle.projection L (E.left ≫ s) ≫ d) ((E.extend L).left ≫ z) (cart.w.trans (Category.assoc ..).symm)
  have hu : u ≫ ZeroCycle.projection L (D.left ≫ q) =
      ZeroCycle.projection L (E.left ≫ s) ≫ d := sq.lift_fst ..
  have hv : u ≫ (D.extend L).left = (E.extend L).left ≫ z := sq.lift_snd ..
  have H : IsPullback u (E.extend L).left (D.extend L).left z := cart.of_right' sq
  have eq : u ≫ (D.extend L).right = (E.extend L).right ≫ extendMap L p r e he := by
    apply pullback.hom_ext
    · change (u ≫ extendMap L _ _ _ D.over) ≫ ZeroCycle.projection L r =
        (extendMap L _ _ _ E.over ≫ extendMap L p r e he) ≫ ZeroCycle.projection L r
      rw [Category.assoc, extendMap_fst, ← Category.assoc, hu, Category.assoc, hd,
        Category.assoc, extendMap_fst, ← Category.assoc (extendMap ..), extendMap_fst,
        Category.assoc]
    · change _ ≫ structureMap L r = _ ≫ structureMap L r
      unfold z at hv
      rw [Category.assoc, (D.extend L).over, ← Category.assoc, hv, Category.assoc,
        extendMap_snd, Category.assoc, extendMap_snd, (E.extend L).over]
  refine (finiteFlatBrauerTrace_baseChange _ H
    (brauerPullback (D.extend L).right b)).trans ?_
  apply congrArg (finiteFlatBrauerTrace (E.extend L).left)
  have h' := congrArg brauerPullback eq
  rw [brauerPullback_comp, brauerPullback_comp] at h'
  exact DFunLike.congr_fun h' b

theorem extend_identity (L : Type) [Field L] [Algebra k L] (p : X ⟶ Spec (.of k)) :
    extendMap L p p (𝟙 X) (Category.id_comp p) = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ ZeroCycle.projection L p = _ ≫ ZeroCycle.projection L p
    rw [extendMap_fst, Category.comp_id, Category.id_comp]
  · change _ ≫ structureMap L p = _ ≫ structureMap L p
    rw [extendMap_snd, Category.id_comp]

/-- Restrict a correspondence without changing the evaluation target. -/
theorem trace_open {s : S ⟶ Spec (.of k)} (D : FlatDiagram q p) (E : FlatDiagram s p)
    (o : S ⟶ Y) (ho : o ≫ q = s) (d : E.source ⟶ D.source)
    (h : IsPullback d E.left D.left o) (he : d ≫ D.right = E.right)
    (b : Br (extended L p)) :
    brauerPullback (extendMap L s q o ho) ((D.extend L).trace b) = (E.extend L).trace b := by
  have H := trace_cartesian D E (𝟙 _) (Category.id_comp _) o ho d h
    (he.trans (Category.comp_id _).symm) b
  rw [extend_identity, brauerPullback_id] at H
  exact H

variable (L) (K : Type) [Field K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- The projection from the direct K-model to the model over the intermediate field L. -/
def project (p : X ⟶ Spec (.of k)) : extended K p ⟶ extended L p :=
  (iteratedExtensionIso L K p).inv ≫ ZeroCycle.projection K (structureMap L p)

theorem project_fst (p : X ⟶ Spec (.of k)) :
    project L K p ≫ ZeroCycle.projection L p = ZeroCycle.projection K p := by
  rw [project, Category.assoc, Iso.inv_comp_eq]
  exact (iteratedExtensionIso_projection L K p).symm

theorem project_snd (p : X ⟶ Spec (.of k)) :
    project L K p ≫ structureMap L p = structureMap K p ≫ toBase L K := by
  have H : ZeroCycle.projection K (structureMap L p) ≫ structureMap L p =
      structureMap K (structureMap L p) ≫ toBase L K := pullback.condition
  rw [project, Category.assoc, H, Iso.inv_comp_eq, ← Category.assoc]
  exact congrArg (· ≫ toBase L K) (iteratedExtensionIso_structure L K p).symm

theorem project_naturality (f : X ⟶ Y) (hf : f ≫ q = p) :
    project L K p ≫ extendMap L p q f hf = extendMap K p q f hf ≫ project L K q := by
  apply pullback.hom_ext
  · change _ ≫ ZeroCycle.projection L q = _ ≫ ZeroCycle.projection L q
    rw [Category.assoc, extendMap_fst, ← Category.assoc, project_fst,
      Category.assoc (extendMap ..), project_fst, extendMap_fst]
  · change _ ≫ structureMap L q = _ ≫ structureMap L q
    rw [Category.assoc, extendMap_snd, project_snd, Category.assoc, project_snd,
      ← Category.assoc, extendMap_snd]

theorem project_square (f : X ⟶ Y) (hf : f ≫ q = p) :
    IsPullback (project L K p) (extendMap K p q f hf) (extendMap L p q f hf) (project L K q) := by
  refine IsPullback.of_right ?_ (project_naturality L K f hf) (extendMap_square L p q f hf).flip
  rw [project_fst, project_fst]
  exact (extendMap_square K p q f hf).flip

theorem trace_restrictScalars (D : FlatDiagram q p) (b : Br (extended L p)) :
    brauerPullback (project L K q) ((D.extend L).trace b) =
      (D.extend K).trace (brauerPullback (project L K p) b) := by
  have sq : IsPullback (project L K (D.left ≫ q)) (D.extend K).left
      (D.extend L).left (project L K q) := project_square L K D.left rfl
  refine (finiteFlatBrauerTrace_baseChange _ sq
    (brauerPullback (D.extend L).right b)).trans ?_
  apply congrArg (finiteFlatBrauerTrace (D.extend K).left)
  have h := congrArg brauerPullback (project_naturality L K D.right D.over)
  rw [brauerPullback_comp, brauerPullback_comp] at h
  exact DFunLike.congr_fun h b

end
end ConjectureE.Transfer.Symmetric
