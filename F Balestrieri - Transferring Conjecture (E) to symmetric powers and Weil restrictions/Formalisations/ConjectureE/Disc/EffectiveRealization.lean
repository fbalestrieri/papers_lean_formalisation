import ConjectureE.Disc.DiscIncidence

/-! # Exact realization of effective cycles on a proper marked parameter space -/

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

variable [IsProper p] {m : ℕ}

/-- A point of the parameter space whose finite fibre yields exactly the given cycle. -/
structure Realization (z : ZeroCycle (extended F p)) where
  pt : Spec (.of F) ⟶ Y
  «over» : pt ≫ s = toBase k F
  ring : CommRingCat.{0}
  [algebra : Algebra F ring]
  [finite : Module.Finite F ring]
  mark : Spec ring ⟶ D.source
  square : IsPullback mark (toBase F ring) D.left pt
  he : (mark ≫ D.right) ≫ p = toBase F ring ≫ toBase k F
  cycle : ofFiniteScheme (structureMap F p) (pullback.lift _ _ he) (pullback.lift_snd _ _ _) = z

attribute [instance] Realization.algebra Realization.finite

theorem realize_fibre (emb : Embedded D) (hr : ∀ y, D.left.finrank y = m)
    {z : ZeroCycle (extended F p)} (hz : z ∈ effective _) (hd : degree (structureMap F p) z = (m : ℤ))
    (S : Separation (structureMap F p) z)
    (t : Spec (.of F⟦X⟧) ⟶ Y) (ht : t ≫ s = base k F⟦X⟧)
    (lifts : ∀ r : Index z, ∃ c : Spec (.of (Residue (structureMap F p) r.1.val)⟦X⟧) ⟶ D.source,
        c ≫ D.left = base F⟦X⟧ _ ≫ t ∧ c ≫ D.right = (S.arc r).map ≫ projection F p) :
    Nonempty (Realization D z) := by
  let P := FiniteChart.ofFinite D.left t
  let A := Special F P.ring
  haveI : Mono (P.family ht) := P.mono ht emb
  have rank : Module.finrank F A = m :=
    (FiniteChart.field_rank P.special_cartesian).trans (hr _)
  have he : (origin F ≫ t) ≫ s = toBase k F := by
    rw [Category.assoc,ht, ← base_comp k F F⟦X⟧, ← Category.assoc,origin_id,Category.id_comp]
    rfl
  choose c hl hm using lifts
  let d (r : Index z) := P.branch ht (S.arc r) (c r) (hl r) (hm r)
  refine ⟨{ pt := origin F ≫ t
            «over» := he
            ring := .of A
            mark := P.marked
            square := P.special_cartesian
            he := P.special_over ht
            cycle := ?_ }⟩
  exact recover (C := P.ring) (A := Special F P.ring) S (P.family ht) d rfl hz
    (hd.trans (congrArg (Nat.cast : ℕ → ℤ) rank.symm)) _ _ (P.special_eval ht)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem realize_effective [IsProper s] [CharZero k] [CharZero F] [Smooth p]
    [AlgebraicGeometry.IsIntegral (extended F p)] [Nontrivial (extended F p)]
    {σ : Type} (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    (j : Fin m) (chart : D.ConfigurationOpen i j)
    (emb : Embedded D) (hr : ∀ y, D.left.finrank y = m)
    {z : ZeroCycle (extended F p)} (hz : z ∈ effective _) (hd : degree (structureMap F p) z = (m : ℤ)) :
    Nonempty (Realization D z) := by
  obtain ⟨S⟩ := separate (structureMap F p) z
  obtain ⟨t,ht,hl⟩ := prolong_arcs D i j chart hz hd S
  exact realize_fibre D emb hr hz hd S t ht hl

end
end ConjectureE.Disc
