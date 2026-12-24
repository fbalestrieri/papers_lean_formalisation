import ConjectureE.Disc.MarkedGeneric
import ConjectureE.Disc.IteratedBaseChange

/-! # Prolonging a marked configuration by properness -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {X Y : Scheme.{0}} {F L : Type} [Field F] [Field L]

theorem prolong (q : X ⟶ Y) [IsProper q] (u : Spec (.of (Generic F)) ⟶ X)
    (v : Spec (.of F⟦X⟧) ⟶ Y) (h : u ≫ q = η F ≫ v) :
    ∃ a : Spec (.of F⟦X⟧) ⟶ X, η F ≫ a = u ∧ a ≫ q = v := by
  let sq : ValuativeCommSq q := ⟨F⟦X⟧, Generic F, u, v, ⟨h⟩⟩
  have hc : (@UniversallyClosed : MorphismProperty Scheme) q := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  letI : sq.commSq.HasLift := hc.1 sq
  exact ⟨sq.commSq.lift,sq.commSq.fac_left,sq.commSq.fac_right⟩

theorem prolong_unique (q : X ⟶ Y) [IsSeparated q] (a b : Spec (.of F⟦X⟧) ⟶ X)
    (h : a ≫ q = b ≫ q) (e : η F ≫ a = η F ≫ b) : a = b := by
  let sq : ValuativeCommSq q :=
    ⟨F⟦X⟧, Generic F, η F ≫ a, a ≫ q, ⟨Category.assoc _ _ _⟩⟩
  haveI : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion q sq
  exact congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (⟨a,rfl,rfl⟩ : sq.commSq.LiftStruct) ⟨b,e.symm,h.symm⟩)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type} [Field k] [CharZero k] [Algebra k F]
    {p : X ⟶ Spec (.of k)} {s : Y ⟶ Spec (.of k)} [IsProper p] [IsProper s]
    (D : Adelic.FlatDiagram s p) {m : ℕ}
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i] (j : Fin m)

omit [CharZero k] [IsProper s] in
theorem prolong_branch [Algebra F L] [Module.Finite F L]
    {u : Spec (.of L) ⟶ extended F p} (a : Arc (structureMap F p) u)
    (t : Spec (.of F⟦X⟧) ⟶ Y) (ht : t ≫ s = base k F⟦X⟧)
    (b : Spec (.of (Generic L)) ⟶ D.source)
    (hl : b ≫ D.left = base (Generic F) (Generic L) ≫ η F ≫ t)
    (hr : b ≫ D.right = η L ≫ a.map ≫ ZeroCycle.projection F p) :
    ∃ c : Spec (.of L⟦X⟧) ⟶ D.source, c ≫ D.left = base F⟦X⟧ L⟦X⟧ ≫ t ∧
        c ≫ D.right = a.map ≫ ZeroCycle.projection F p := by
  have comm : b ≫ D.left = η L ≫ base F⟦X⟧ L⟦X⟧ ≫ t := by
    rw [hl,← Category.assoc,← Category.assoc, generic_cartesian.w]
  obtain ⟨c,hc,hc'⟩ := prolong D.left b _ comm
  refine ⟨c,hc',prolong_unique p _ _ ?_ ?_⟩
  · rw [Category.assoc,D.over,← Category.assoc,hc',Category.assoc,ht,
      ← base_comp k F F⟦X⟧, ← Category.assoc,base_comp,
      Category.assoc a.map]
    have h : ZeroCycle.projection F p ≫ p = structureMap F p ≫ base k F :=
      pullback.condition
    rw [h,← Category.assoc a.map, a.over]
  · rw [← Category.assoc,hc,hr]

theorem prolong_arcs (chart : D.ConfigurationOpen i j)
    {z : ZeroCycle (extended F p)} (hz : z ∈ effective _) (hd : degree (structureMap F p) z = (m : ℤ))
    (S : Separation (structureMap F p) z) :
    ∃ t : Spec (.of F⟦X⟧) ⟶ Y, t ≫ s = base k F⟦X⟧ ∧
      ∀ r : Index z, ∃ c : Spec (.of (Residue (structureMap F p) r.1.val)⟦X⟧) ⟶ D.source,
        c ≫ D.left = base F⟦X⟧ _ ≫ t ∧ c ≫ D.right = (S.arc r).map ≫ ZeroCycle.projection F p := by
  classical
  haveI : CharZero (Generic F) := Algebra.charZero_of_charZero k _
  have degree_eq := (directSupport_degree F (Generic F) p S.genericSupport).trans
    ((S.generic_degree hz).trans hd)
  obtain ⟨y,hy,lift⟩ := generic_lifts D i j chart _ degree_eq
  obtain ⟨t,ht,ht'⟩ := prolong s y (base k F⟦X⟧) (by rw [hy,η,base_comp])
  refine ⟨t,ht',fun r => ?_⟩
  let L := Residue (structureMap F p) r.1.val
  let g := (S.arc r).generic ≫ (direct F (Generic F) p).hom
  have h : g ≫ structureMap (Generic F) p = base (Generic F) (Generic L) := by
    rw [show g = _ from rfl,Category.assoc,direct_snd,Arc.generic_snd]
  have mem : ZeroCycles.imagePoint g (ZeroCycles.Localization.fieldPoint (Generic L)) ∈
      directSupport F (Generic F) p S.genericSupport :=
    Finset.mem_image.mpr ⟨_,S.mem_support r,rfl⟩
  obtain ⟨b,hl,hr⟩ := lift (Generic L) g h mem
  rw [← ht] at hl
  rw [show g = _ from rfl,Category.assoc,direct_fst,← Category.assoc _ (ZeroCycle.projection _ _),
    Arc.generic_fst,Category.assoc] at hr
  exact prolong_branch D (S.arc r) t ht' b hl hr

end
end ConjectureE.Disc
