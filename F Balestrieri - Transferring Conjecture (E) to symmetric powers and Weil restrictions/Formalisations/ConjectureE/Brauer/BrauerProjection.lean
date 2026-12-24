import ConjectureE.Brauer.TraceTransitivity

/-! # Projection and corestriction formulas for Brauer evaluation

All maps on Brauer groups in this file are induced by actual morphisms
of étale sheaves. No choice of a local invariant is involved.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.BrauerFibreTrace
namespace ConjectureE.Brauer
open ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k L : Type u} [Field k] [CharZero k] [Field L] {X Y : Scheme.{u}}

def transferValues (k : Type u) [Field k] [CharZero k] : FieldInvariants k (FieldBr k) where
  value φ hφ := fieldTransfer φ hφ
  restrict := by
    intro K E _ _ φ ψ hφ hψ b
    letI : CharZero K := charZero_of_injective_ringHom φ.injective
    exact fieldTransfer_restrict φ ψ hφ hψ b

theorem transfer_congr {φ ψ : k →+* L} (h : φ = ψ) (hφ : φ.Finite) (hψ : ψ.Finite) :
    fieldTransfer φ hφ = fieldTransfer ψ hψ := by subst ψ; rfl

theorem transfer_id (h : (RingHom.id k).Finite) (a : FieldBr k) :
    fieldTransfer (RingHom.id k) h a = a := by
  have H := fieldTransfer_pullback (RingHom.id k) h a
  change fieldTransfer _ h (brauerPullback (Spec.map (𝟙 _)) a) = fieldDegree (RingHom.id k) • a at H
  rw [Spec.map_id, brauerPullback_id, fieldDegree_id, one_smul] at H
  exact H

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

/-- Projection formula, valid also for the map from the total space
of a finite family to a proper target. -/
theorem eval_push [JacobsonSpace X] (g : Y ⟶ X) [LocallyOfFiniteType g]
    (z : ZeroCycle Y) (b : Br X) :
    eval p (push g z) b = eval (g ≫ p) z (brauerPullback g b) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of y =>
    let x : ClosedPoint X := ⟨g y.val,g.closePoints_subset_preimage_closedPoints y.property⟩
    let φ := residueMap p x.val
    let ψ := (g.residueFieldMap y.val).hom
    have hφ := residueMap_finite p x
    have hψ := ZeroCycles.residueFieldMap_finite g y
    letI : CharZero (X.residueField x.val) := charZero_of_injective_ringHom φ.injective
    have e : Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecResidueField x.val =
        Y.fromSpecResidueField y.val ≫ g := g.SpecMap_residueFieldMap_fromSpecResidueField y.val
    change eval p (push g (point y)) _ = eval _ (point y) _
    rw [push_point, map_nsmul, eval_point, eval_point, AddMonoidHom.nsmul_apply]
    have eq := fieldTransfer_restrict φ ψ hφ hψ
      (brauerPullback (X.fromSpecResidueField x.val) b)
    have hbase : residueMap (g ≫ p) y.val = ψ.comp φ := residueMap_comp p g y.val
    change _ = fieldTransfer _ (residueMap_finite (g ≫ p) y)
      (((brauerPullback (Y.fromSpecResidueField y.val)).comp (brauerPullback g)) b)
    rw [← brauerPullback_comp, ← e, brauerPullback_comp, transfer_congr hbase _ (hψ.comp hφ)]
    exact eq.symm
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht]
  | neg z hz => simp only [map_neg, AddMonoidHom.neg_apply, hz]

theorem eval_field (s : Spec (.of L) ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hs : (Spec.preimage s).hom.Finite) (b : FieldBr L) :
    eval s (point (specPoint L)) b = fieldTransfer _ hs b := by
  have h := eval_field_immersion (transferValues k) s (𝟙 _) b
  rw [brauerPullback_id] at h
  have e : ZeroCycles.imagePoint (𝟙 _) (ZeroCycles.Localization.fieldPoint L) = specPoint L :=
    Subtype.ext (Subsingleton.elim _ _)
  rw [e] at h
  refine h.trans ?_
  have he : (Spec.preimage (𝟙 _ ≫ s)).hom = (Spec.preimage s).hom := by rw [Category.id_comp]
  rw [← transfer_congr he (by rw [he]; exact hs) hs]
  rfl

theorem eval_fieldPoint [JacobsonSpace X] (g : Spec (.of L) ⟶ X) [LocallyOfFiniteType g]
    (h : (Spec.preimage (g ≫ p)).hom.Finite) (b : Br X) :
    eval p (ofFieldPoint g) b = fieldTransfer _ h (brauerPullback g b) := by
  rw [ofFieldPoint, eval_push, eval_field _ h]

theorem eval_section [JacobsonSpace X] (g : Spec (.of k) ⟶ X) [LocallyOfFiniteType g]
    (h : g ≫ p = 𝟙 _) (b : Br X) :
    eval p (ofFieldPoint g) b = brauerPullback g b := by
  have e : (Spec.preimage (g ≫ p)).hom = RingHom.id k := by rw [h, Spec.preimage_id]; rfl
  have hf : (RingHom.id k).Finite := RingHom.Finite.of_surjective _ Function.surjective_id
  rw [eval_fieldPoint p g (by rw [e]; exact hf), transfer_congr e _ hf, transfer_id]

section Transfer

variable [CharZero L] (φ : k →+* L) (hφ : φ.Finite)
    (s : Y ⟶ Spec (.of L)) [LocallyOfFiniteType s]

/-- Changing the structure field of a cycle acts on its evaluation by
the cohomological transfer. -/
theorem eval_comp (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (he : t = s ≫ Spec.map (CommRingCat.ofHom φ)) (z : ZeroCycle Y) (b : Br Y) :
    eval t z b = fieldTransfer φ hφ (eval s z b) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of y =>
    change eval t (point y) b = fieldTransfer _ _ (eval s (point y) b)
    rw [eval_point, eval_point]
    have h : residueMap t y.val = (residueMap s y.val).comp φ := by
      unfold residueMap
      rw [he, ← Category.assoc, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp]
      rfl
    unfold atClosedPoint
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      transfer_congr h _ ((residueMap_finite s y).comp hφ)]
    exact fieldTransfer_comp φ (residueMap s y.val) hφ (residueMap_finite s y) _
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht]
  | neg z hz => simp only [map_neg, AddMonoidHom.neg_apply, hz]

variable [Algebra k L] [Module.Finite k L]

theorem eval_norm (z : ZeroCycle (extended L p)) (b : Br X) :
    eval p (ZeroCycle.norm L p z) b =
      fieldTransfer (algebraMap k L) (RingHom.finite_algebraMap.mpr inferInstance)
        (eval (structureMap L p) z (brauerPullback (projection L p) b)) := by
  haveI := projection_finite L p
  haveI := LocallyOfFiniteType.jacobsonSpace p
  unfold ZeroCycle.norm
  rw [eval_push]
  exact eval_comp (algebraMap k L) _ (structureMap L p) _
    CategoryTheory.Limits.pullback.condition z _

end Transfer
end
end ConjectureE.Brauer
