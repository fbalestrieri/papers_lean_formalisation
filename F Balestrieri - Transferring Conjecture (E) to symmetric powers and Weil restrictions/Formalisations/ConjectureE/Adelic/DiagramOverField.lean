import ConjectureE.GeometricModels.MarkedEffective
import ConjectureE.Core.PointCharacters

/-! # The finite flat correspondence after any field extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.FlatCurvePullback
namespace ConjectureE.Adelic.FlatDiagram
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 3500

attribute [local instance] extend_finite extend_flat extend_lfp

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X V : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {s : V ⟶ Spec (.of k)} [IsProper p] [IsProper s]
    (D : FlatDiagram s p)

variable [CharZero F]

def overField (F : Type) [Field F] [Algebra k F] [CharZero F] :
    CH0 (structureMap F s) →+ CH0 (structureMap F p) :=
  let q := D.left ≫ s
  haveI := extendMap_ft F q p D.right D.over
  (CH0.push (structureMap F q) (structureMap F p) (extendMap F q p D.right D.over)
    (extendMap_snd ..)).comp
      (CH0.flatPull (structureMap F s) (structureMap F q) (extendMap F q s D.left rfl))

/-- The arithmetic correspondence sends the class of a realising point
to the class of the given effective cycle, with all its multiplicities. -/
theorem realized {z : ZeroCycle (extended F p)} (r : Disc.Realization D z) :
    ∃ x : RationalPoint (structureMap F s),
      D.overField F (RationalPoint.cls _ x) = CH0.mk _ z := by
  let q := D.left ≫ s
  let π := extendMap F q s D.left rfl
  let e := extendMap F q p D.right D.over
  let y : RationalPoint (structureMap F s) := ⟨liftPoint s r.pt r.over,pullback.lift_snd ..⟩
  have h : y.val ≫ projection F s = r.pt := pullback.lift_fst ..
  let g := toBase F r.ring
  haveI : IsFinite g := finite_over_base
  have sq := (extendMap_square F q s D.left rfl).flip
  have cart : IsPullback r.mark g D.left (y.val ≫ projection F s) := by
    rw [h]
    exact r.square
  let j := sq.lift r.mark (g ≫ y.val) (by rw [cart.w,Category.assoc])
  have pb : IsPullback j g π y.val := cart.of_right' sq
  have hj : j ≫ projection F q = r.mark := sq.lift_fst _ _ _
  haveI : IsClosedImmersion y.val := isClosedImmersion_of_comp_eq_id _ _ y.property
  haveI : IsClosedImmersion j := MorphismProperty.of_isPullback pb.flip inferInstance
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap F p)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap F s)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap F q)
  haveI : LocallyOfFiniteType e := extendMap_ft _ _ _ _ _
  have h₁ : (j ≫ e) ≫ projection F p = r.mark ≫ D.right := by
    rw [Category.assoc, extendMap_fst, ← Category.assoc, hj]
  have h₂ : (j ≫ e) ≫ structureMap F p = g := by
    rw [Category.assoc, extendMap_snd, ← extendMap_snd F q s D.left rfl,
      ← Category.assoc, pb.w, Category.assoc, y.property, Category.comp_id]
  have eq : j ≫ e = pullback.lift _ _ r.he :=
    pullback.hom_ext (h₁.trans (pullback.lift_fst ..).symm) (h₂.trans (pullback.lift_snd ..).symm)
  refine ⟨y,?_⟩
  rw [overField,AddMonoidHom.comp_apply,RationalPoint.cls,CH0.flatPull_mk,CH0.push_mk]
  apply congrArg (CH0.mk _)
  change push e (pullCycles π (push y.val (point _))) = _
  rw [push_eq_pushforward y.val,pull_closed_push _ _ _ _ pb.flip,← push_eq_pushforward j,
    ← push_comp]
  haveI := IsArtinianRing.of_finite F r.ring
  refine (congrArg (push (j ≫ e)) (pull_specPoint F r.ring)).trans ?_
  exact (show ∀ (f : Spec r.ring ⟶ extended F p) [LocallyOfFiniteType f],
      f = pullback.lift _ _ r.he → push f (fundamental r.ring) = z from
    fun _ _ h => by subst_vars; exact r.cycle) _ eq

theorem carry_distinct {l : ℕ} (h : CH0.Distinct (structureMap F p) l)
    (real : ∀ z : ZeroCycle (extended F p), z ∈ effective _ → degree (structureMap F p) z = 2 →
      Nonempty (Disc.Realization D z)) :
    Nonempty (CH0.Distinct (structureMap F s) l) := by
  let q := structureMap F p
  let a (x : RationalPoint q) := sectionCycle q x.val x.property
  have ha (x) : a x ∈ effective _ := by
    unfold a
    rw [RationalPoint.section_point q x]
    exact effective_point _
  have hd (x) : degree q (a x) = 1 := degree_sectionCycle q x.val x.property
  have H (x : RationalPoint q) : ∃ t : RationalPoint (structureMap F s),
      D.overField F (RationalPoint.cls _ t) = RationalPoint.cls q h.x + RationalPoint.cls q x := by
    obtain ⟨r⟩ := real _ (add_mem (ha h.x) (ha x)) (by rw [map_add,hd,hd]; norm_num)
    obtain ⟨t,ht⟩ := D.realized r
    rw [map_add] at ht
    exact ⟨t,ht⟩
  obtain ⟨x,hx⟩ := H h.x
  obtain ⟨y,hy⟩ := H h.y
  refine ⟨x,y,h.χ.comp (D.overField F),?_⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,hx,hy,map_add,map_add,add_sub_add_left_eq_sub]
  exact h.value

end
end ConjectureE.Adelic.FlatDiagram
