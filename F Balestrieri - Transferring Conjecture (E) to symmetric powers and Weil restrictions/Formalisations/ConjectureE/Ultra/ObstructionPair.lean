import ConjectureE.Ultra.LinkedTransfer

/-! # Detecting distinct classes over a single affine chart -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} [IsProper p] {l : ℕ}

namespace Obstruction
variable (B : Obstruction p l)

theorem projected (x : RationalPoint (structureMap B.L p)) :
    (x.val ≫ projection B.L p) ≫ p = toBase k B.L := by
  rw [Category.assoc,show projection B.L p ≫ p = structureMap B.L p ≫ toBase k B.L
    from pullback.condition,← Category.assoc,x.property,Category.id_comp]

def pair : space B.L ⟶ pullback p p :=
  pullback.lift (B.d.x.val ≫ projection B.L p) (B.d.y.val ≫ projection B.L p)
    ((B.projected B.d.x).trans (B.projected B.d.y).symm)

theorem over_base : B.pair ≫ pullback.fst p p ≫ p = toBase k B.L := by
  rw [← Category.assoc,pair,pullback.lift_fst,B.projected]

theorem disagrees (hl : Nat.Prime l) :
    ¬Agreement p l (B.pair ≫ pullback.fst p p) (B.pair ≫ pullback.snd p p) := by
  letI : Fact l.Prime := ⟨hl⟩
  rw [pair,pullback.lift_fst,pullback.lift_snd]
  intro h
  have he := h B.L (𝟙 _) (by rw [Category.id_comp,B.projected])
    (by rw [Category.id_comp,B.projected]) B.d.χ
  simp only [Category.id_comp,valueAt_rat] at he
  exact one_ne_zero (B.d.value.symm.trans (sub_eq_zero.mpr he))

end Obstruction

theorem pair_of_sequence (hl : Nat.Prime l)
    (B : ℕ → Obstruction p l)
    (hB : ∀ c : k, ∀ᶠ i in atTop, (B i).data.Contains (algebraMap k (B i).L c))
    (U : Ultrafilter ℕ) (hu : U ≤ (atTop : Filter ℕ)) :
    ∃ B : ℕ → Obstruction p l, (∀ c : k, ∀ᶠ i in U, (B i).data.Contains (algebraMap k (B i).L c)) ∧
      ∃ x y : space (Product U (fun i => (B i).L)) ⟶ X,
        x ≫ p = spec (assemble U fun i => algebraMap k (B i).L) ∧ x ≫ p = y ≫ p ∧
        ¬Linked p l x y := by
  haveI :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst p p ≫ p)
  obtain ⟨e,W,hW,u,hu',z,hz⟩ := common_chart fun i => (B i).pair
  let D := fun i => B (e i)
  let a := u ≫ pullback.fst p p
  let b := u ≫ pullback.snd p p
  let j := fun i => algebraMap k (D i).L
  have eq : a ≫ p = b ≫ p := by simp only [a,b,Category.assoc,pullback.condition]
  have hx (i) : z i ≫ a ≫ p = spec (j i) := by
    rw [show a = u ≫ _ from rfl,Category.assoc,← Category.assoc,hz]
    exact (D i).over_base
  refine ⟨D,?_,limitPoint U z ≫ a,limitPoint U z ≫ b,
    (Category.assoc ..).trans (limit_over U z (a ≫ p) j hx),?_,?_⟩
  · intro c
    have ht := e.injective.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at ht
    exact (ht.eventually (hB c)).filter_mono hu
  · rw [Category.assoc,eq,Category.assoc _ b]
  intro H
  obtain ⟨i,hi⟩ := (linked_specialize U p a b eq j z hx H).exists
  unfold a b at hi
  rw [← Category.assoc,← Category.assoc,hz] at hi
  exact (D i).disagrees hl hi

end
end ConjectureE.Ultra
