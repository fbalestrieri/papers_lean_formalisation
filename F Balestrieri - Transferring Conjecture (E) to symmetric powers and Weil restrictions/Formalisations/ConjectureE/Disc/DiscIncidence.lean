import ConjectureE.Disc.ProlongArcs

/-! # The marked family along a disc in the parameter space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries TensorProduct
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

attribute [local instance] originAlgebra Algebra.TensorProduct.rightAlgebra

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {s : Y ⟶ Spec (.of k)}
    (D : Adelic.FlatDiagram s p)

/-- The projections determine a marked point. -/
def Embedded : Prop :=
  ∀ {W : Scheme.{0}} {a b : W ⟶ D.source}, a ≫ D.left = b ≫ D.left →
    a ≫ D.right = b ≫ D.right → a = b

variable {D} {t : Spec (.of F⟦X⟧) ⟶ Y} (ht : t ≫ s = base k F⟦X⟧)
    (P : FiniteChart D.left t)

namespace FiniteChart

include ht in
theorem «over» : (P.lift ≫ D.right) ≫ p =
    (base F⟦X⟧ P.ring ≫ base F F⟦X⟧) ≫ toBase k F := by
  rw [Category.assoc,D.over,← Category.assoc,P.sq.w,Category.assoc,ht,
    Category.assoc]
  exact congrArg (base F⟦X⟧ P.ring ≫ ·) (base_comp k F F⟦X⟧).symm

def eval : Spec P.ring ⟶ extended F p := pullback.lift _ _ (P.over ht)

theorem eval_fst : P.eval ht ≫ projection F p = P.lift ≫ D.right := pullback.lift_fst _ _ _

theorem eval_snd : P.eval ht ≫ structureMap F p =
    base F⟦X⟧ P.ring ≫ base F F⟦X⟧ := pullback.lift_snd _ _ _

def family : Spec P.ring ⟶ space (structureMap F p) := pullback.lift _ _ (P.eval_snd ht)

theorem family_fst : P.family ht ≫ pullback.fst (structureMap F p) (base F F⟦X⟧) =
    P.eval ht := pullback.lift_fst _ _ _

theorem family_snd : P.family ht ≫ pullback.snd (structureMap F p) (base F F⟦X⟧) =
    base F⟦X⟧ P.ring := pullback.lift_snd _ _ _

theorem mono (emb : Embedded D) : Mono (P.family ht) := by
  constructor
  intro W a b h
  have he := congrArg (· ≫ pullback.snd (structureMap F p) (base F F⟦X⟧)) h
  dsimp only at he
  rw [Category.assoc,Category.assoc,P.family_snd] at he
  refine P.sq.hom_ext (emb ?_ ?_) he
  · rw [Category.assoc,Category.assoc,P.sq.w,← Category.assoc,← Category.assoc,he]
  · have hh := congrArg (· ≫ pullback.fst (structureMap F p) (base F F⟦X⟧)) h
    dsimp only at hh
    rw [Category.assoc,Category.assoc,P.family_fst] at hh
    rw [Category.assoc,Category.assoc,← P.eval_fst ht,← Category.assoc,← Category.assoc,hh]

def branch {L : Type} [Field L] [Algebra F L] [Module.Finite F L]
    {u : Spec (.of L) ⟶ extended F p} (a : Arc (structureMap F p) u)
    (c : Spec (.of L⟦X⟧) ⟶ D.source) (hl : c ≫ D.left = base F⟦X⟧ L⟦X⟧ ≫ t)
    (hr : c ≫ D.right = a.map ≫ projection F p) : Branch (P.family ht) a := by
  let b := P.sq.lift c _ hl
  have hb : b ≫ base F⟦X⟧ P.ring = base F⟦X⟧ L⟦X⟧ := P.sq.lift_snd _ _ _
  have hb' : b ≫ P.lift = c := P.sq.lift_fst _ _ _
  refine Branch.ofMap b hb ?_
  apply pullback.hom_ext
  · rw [Category.assoc,P.family_fst,Arc.section_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, P.eval_fst, ← Category.assoc, hb',hr]
    · rw [Category.assoc,P.eval_snd,← Category.assoc,hb,base_comp,a.over]
  · rw [Category.assoc,P.family_snd,hb,Arc.section_snd]

abbrev marked := base P.ring (Special F P.ring) ≫ P.lift

omit [Algebra k F] in
theorem special_cartesian :
    IsPullback P.marked (toBase F (Special F P.ring)) D.left (origin F ≫ t) :=
  (special_square F P.ring).paste_horiz P.sq

include ht in
theorem special_over :
    (P.marked ≫ D.right) ≫ p = toBase F (Special F P.ring) ≫ toBase k F := by
  rw [Category.assoc,D.over, ← Category.assoc,P.special_cartesian.w,Category.assoc,
    Category.assoc,ht, ← base_comp k F F⟦X⟧, ← Category.assoc (origin F),
    origin_id,Category.id_comp]
  rfl

theorem special_eval :
    pullback.lift _ _ (P.special_over ht) = base P.ring (Special F P.ring) ≫
      P.family ht ≫ pullback.fst (structureMap F p) (base F F⟦X⟧) := by
  rw [P.family_fst]
  apply pullback.hom_ext
  · rw [pullback.lift_fst,Category.assoc _ (P.eval ht),P.eval_fst,marked,Category.assoc]
  · rw [pullback.lift_snd,Category.assoc,P.eval_snd,← Category.assoc,
      (special_square F P.ring).w,Category.assoc,origin_id,Category.comp_id]
    rfl

end FiniteChart
end
end ConjectureE.Disc
