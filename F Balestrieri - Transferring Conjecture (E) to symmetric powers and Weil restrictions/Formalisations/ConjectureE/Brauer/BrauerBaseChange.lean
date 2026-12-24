import ConjectureE.Brauer.ArtinTrace

/-! # Base change and specialization of Brauer evaluation

The transfer for a finite flat morphism is compatible with every change
of base. Calculating both sides on finite schemes gives restriction of
cycle evaluation and the specialization formula for finite families.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open scoped Polynomial TensorProduct
namespace ConjectureE.Brauer
open ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] ZeroCycle.finite_over_base flat_over_field
variable {k L F A : Type u} [Field k] [CharZero k] [Field L] [Field F] [CommRing A]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

theorem eval_structure_congr (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (e : p = q) : eval p = eval q := by subst q; rfl

theorem eval_finite [Algebra k A] [Module.Finite k A] (g : Spec (.of A) ⟶ X)
    (hg : g ≫ p = toBase k A) (b : Br X) :
    eval p (ofFiniteScheme p g hg) b =
      finiteFlatBrauerTrace (toBase k A) (brauerPullback g b) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := IsArtinianRing.of_finite k A
  letI := finite_source_ft p g hg
  rw [ofFiniteScheme, eval_push, eval_structure_congr _ _ hg, eval_fundamental]

section Restriction
variable (L) [Algebra k L] [CharZero L] [Algebra k F] [Module.Finite k F]

omit [CharZero k] in
theorem eval_extendedPoint (x : Spec (.of F) ⟶ X) (hx : x ≫ p = toBase k F)
    (b : Br X) :
    eval (structureMap L p) (extendedPoint L p x hx) (brauerPullback (projection L p) b) =
      brauerPullback (toBase k L)
        (finiteFlatBrauerTrace (toBase k F) (brauerPullback x b)) := by
  let i := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : F →ₐ[k] L ⊗[k] F).toRingHom)
  have hc : IsPullback (toBase L (L ⊗[k] F)) i (toBase k L) (toBase k F) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k L F)
  have he : tensorPoint L p x hx ≫ projection L p = i ≫ x := pullback.lift_fst _ _ _
  rw [extendedPoint, eval_finite, finiteFlatBrauerTrace_baseChange _ hc.flip,
    ← AddMonoidHom.comp_apply (brauerPullback (tensorPoint L p x hx)),
    ← brauerPullback_comp, he, brauerPullback_comp]
  rfl

theorem eval_baseChange (z : ZeroCycle X) (b : Br X) :
    eval (structureMap L p) (baseChange L p z) (brauerPullback (projection L p) b) =
      brauerPullback (toBase k L) (eval p z b) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    letI : Algebra k (X.residueField x.val) := (residueMap p x.val).toAlgebra
    letI : Module.Finite k (X.residueField x.val) := residueMap_finite p x
    rw [baseChange, FreeAbelianGroup.lift_apply_of]
    refine (eval_extendedPoint (F := X.residueField x.val) L p _
      (residue_over_base p x) b).trans ?_
    change _ = brauerPullback _ (eval p (point x) b)
    rw [eval_point]
    rfl
  | neg z hz => simp only [map_neg, AddMonoidHom.neg_apply, hz]
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht]

end Restriction

section Specialization
open Family
attribute [local instance] Family.parameter_finite Family.parameter_flat

theorem eval_fiber [Algebra k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A]
    (g : Spec (.of A) ⟶ X) (hg : g ≫ p = base k A) (t : k) (b : Br X) :
    eval p (fiber p g hg t) b = brauerPullback (atMap t)
      (finiteFlatBrauerTrace (parameter k A) (brauerPullback g b)) := by
  letI := (Polynomial.evalRingHom t).toAlgebra
  have hc := fiber_cartesian k A t
  rw [fiber, eval_finite, finiteFlatBrauerTrace_baseChange _ hc.flip, brauerPullback_comp]
  rfl

end Specialization

end
end ConjectureE.Brauer
