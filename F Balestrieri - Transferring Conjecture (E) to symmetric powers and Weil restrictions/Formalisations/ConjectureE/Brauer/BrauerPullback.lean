import ConjectureE.Brauer.BrauerBaseChange

/-! # The finite flat projection formula on cycles

Evaluation after pulling a zero-cycle back with its local fibre lengths
equals evaluation against the finite flat Brauer trace. This holds for
all cycles, including those meeting the branch locus.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.FlatCurvePullback
namespace ConjectureE.Brauer
open ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] ZeroCycle.finite_over_base flat_over_field
variable {k : Type u} [Field k] [CharZero k] {X Y Z : Scheme.{u}}

theorem eval_pull_field (s : Z ⟶ Spec (.of k)) [IsFinite s] [Flat s]
    [LocallyOfFinitePresentation s] (a : Br Z) :
    eval s (pullCycles s (point (specPoint k))) a = finiteFlatBrauerTrace s a := by
  letI : IsAffine Z := isAffine_of_isAffineHom s
  letI := LocallyOfFiniteType.jacobsonSpace s
  let A := Γ(Z, ⊤)
  let e := Z.isoSpec.inv
  let φ := Spec.preimage (e ≫ s)
  letI : Algebra k A := φ.hom.toAlgebra
  have he : e ≫ s = toBase k A := (Spec.map_preimage _).symm
  haveI : IsFinite (Spec.map φ) := by dsimp [φ]; rw [Spec.map_preimage]; infer_instance
  haveI : Module.Finite k A := (IsFinite.SpecMap_iff φ).mp inferInstance
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hc : IsPullback e (toBase k A) s (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have h := finiteFlatBrauerTrace_baseChange s hc a
  rw [brauerPullback_id, AddMonoidHom.id_apply] at h
  rw [← push_iso_pull _ _ _ he, eval_push, eval_structure_congr _ _ he]
  erw [pull_specPoint k A, eval_fundamental k A, h]
  rfl

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : Y ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

theorem eval_pull_point (x : ClosedPoint X) (b : Br Y) :
    eval (f ≫ p) (pullCycles f (point x)) b = atClosedPoint p x (finiteFlatBrauerTrace f b) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (f ≫ p)
  let F := X.residueField x.val
  let φ := residueMap p x.val
  letI : CharZero F := charZero_of_injective_ringHom φ.injective
  let j := X.fromSpecResidueField x.val
  haveI : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp x.property
  let i := pullback.fst f j
  let s := pullback.snd f j
  have hc : IsPullback i s f j := IsPullback.of_hasPullback f j
  have ex : point x = ZeroCycles.pushforward j (point (specPoint F)) := by
    rw [← push_eq_pushforward]
    exact (of_residue_point p x).symm
  have eq : i ≫ f ≫ p = s ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Category.assoc, hc.w, Category.assoc]
    exact congrArg (s ≫ ·) (Spec.map_preimage (j ≫ p)).symm
  rw [ex, pull_closed_push _ _ _ _ hc.flip, ← push_eq_pushforward, eval_push,
    eval_comp φ (residueMap_finite p x) s _ eq]
  erw [eval_pull_field (k := F) s, ← finiteFlatBrauerTrace_baseChange _ hc]
  rfl

theorem eval_pull (z : ZeroCycle X) (b : Br Y) :
    eval (f ≫ p) (pullCycles f z) b = eval p z (finiteFlatBrauerTrace f b) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    change eval (f ≫ p) (pullCycles f (point x)) b = eval p (point x) _
    rw [eval_pull_point, eval_point]
  | neg z hz => simp only [map_neg, AddMonoidHom.neg_apply, hz]
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht]

end
end ConjectureE.Brauer
