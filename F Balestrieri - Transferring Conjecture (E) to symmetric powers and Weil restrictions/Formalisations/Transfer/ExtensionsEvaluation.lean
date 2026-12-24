import ConjectureE.Adelic.NumberFieldLocalPoints
import ConjectureE.Adelic.UniformEvaluation

/-! # Local vanishing and the evaluation calculation in Propositions 3.2 and 3.4 -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p]

/-- At a place outside the exceptional set for a Brauer class, all
points over finite extensions evaluate to zero. The residue field can
be a proper subfield of the field of definition of the point. -/
theorem evaluation_zero_of_not_bad (b : Br Y) (v : Place F) (hv : ¬ Bad p b v)
    (L : Type) [Field L] [Algebra v.FieldAt L] [Module.Finite v.FieldAt L]
    (x : Spec (.of L) ⟶ localScheme p v) (hx : x ≫ Adelic.over p v = toBase v.FieldAt L) :
    brauerPullback (x ≫ projection v.FieldAt p) b = 0 := by
  letI := LocallyOfFiniteType.jacobsonSpace (Adelic.over p v)
  letI := finite_source_ft (Adelic.over p v) x hx
  let y : ClosedPoint (localScheme p v) :=
    ⟨x (IsLocalRing.closedPoint L),x.closePoints_subset_preimage_closedPoints
      (show IsLocalRing.closedPoint L ∈ closedPoints (Spec (.of L)) from isClosed_singleton)⟩
  have H : brauerPullback ((localScheme p v).fromSpecResidueField y.val ≫
      projection v.FieldAt p) b = 0 := by
    by_contra h
    exact hv ⟨y,h⟩
  obtain ⟨φ,hφ⟩ := Disc.factor_at x y.val rfl
  rw [← hφ,Category.assoc,brauerPullback_comp,AddMonoidHom.comp_apply,H,map_zero]

/-- Lemma 2.3. The same enlarged finite exceptional set works for all
finite extensions of every remaining completion and all the indicated
Brauer classes, with no bound on the degrees of the extensions. -/
theorem lemma_2_3 (hp : Variety p) (A : Set (Br Y)) (hA : A.Finite)
    (S : Set (Place F)) (hS : S.Finite) :
    ∃ T : Set (Place F), T.Finite ∧ S ⊆ T ∧ ∀ v ∉ T,
      v.isFin ∧ Nonempty (RationalPoint (Adelic.over p v)) ∧
        ∀ (b : Br Y), b ∈ A → ∀ (L : Type) [Field L] [Algebra v.FieldAt L]
          [Module.Finite v.FieldAt L] (x : Spec (.of L) ⟶ localScheme p v),
          x ≫ Adelic.over p v = toBase v.FieldAt L →
          brauerPullback (x ≫ projection v.FieldAt p) b = 0 := by
  obtain ⟨B,hB,hgood⟩ := local_points_outside p hp
  let E (b : Br Y) := {v | Bad p b v}
  have hE (b : Br Y) (_ : b ∈ A) : (E b).Finite := finite_evaluation p b
  refine ⟨S ∪ (B ∪ ⋃ b ∈ A, E b),hS.union (hB.union (hA.biUnion hE)),
    Set.subset_union_left,?_⟩
  intro v hv
  obtain ⟨hf,x,hx⟩ := hgood v (fun h => hv (.inr (.inl h)))
  refine ⟨hf,⟨⟨x,hx⟩⟩,fun b hb => evaluation_zero_of_not_bad p b v ?_⟩
  exact fun h => hv (.inr (.inr (Set.mem_biUnion (t := E) hb h)))

/-- The equality used to replace the signed cycle by the effective
one before taking local invariants. -/
theorem evaluation_congr (v : Place F) (b : Br Y) {N : ℕ} (hb : N • b = 0)
    {c z : ZeroCycle (localScheme p v)} (h : ∃ w, c - z = N • w) :
    eval (Adelic.over p v) c (brauerPullback (projection v.FieldAt p) b) =
    eval (Adelic.over p v) z (brauerPullback (projection v.FieldAt p) b) := by
  obtain ⟨w, hw⟩ := h
  apply sub_eq_zero.mp
  rw [← AddMonoidHom.sub_apply, ← map_sub, hw, map_nsmul, AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← map_nsmul, hb, map_zero, map_zero]

end
end ConjectureE.Transfer
