import ConjectureE.SheafLift.ProductTraceSum

/-! # Splitting off a section in a finite flat trace -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k] [CharZero k]

variable {P R : Scheme.{0}} (f : P ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (u : Y ⟶ P) [IsOpenImmersion u]
    (v : R ⟶ P) [IsOpenImmersion v] [IsFinite (v ≫ f)] (q : X ⟶ Y)

def sectionMap (h : u ≫ f = 𝟙 Y) : X ⟶ pullback q f :=
  pullback.lift (𝟙 _) (q ≫ u) (by rw [Category.assoc, h, Category.id_comp, Category.comp_id])

def residualMap : pullback q (v ≫ f) ⟶ pullback q f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ v)
    (by rw [Category.assoc, pullback.condition])

/-- Split the trace into the distinguished sheet and its complement,
after arbitrary base change. -/
theorem trace_section (h : u ≫ f = 𝟙 Y) (hc : IsCompl u.opensRange v.opensRange)
    (z : H (pullback q f) n r) :
    tr (pullback.fst q f) n r z =
      rootsPullback (sectionMap f u q h) n r z +
        tr (pullback.fst q (v ≫ f)) n r (rootsPullback (residualMap f v q) n r z) := by
  let D : Bool → Scheme.{0} := fun i => Bool.casesOn i R Y
  let j : ∀ i, D i ⟶ P := fun i => Bool.casesOn (motive := fun i => D i ⟶ P) i v u
  let d : ∀ i, D i ⟶ Y :=
    fun i => Bool.casesOn (motive := fun i => D i ⟶ Y) i (v ≫ f) (𝟙 Y)
  have e : ∀ i, j i ≫ f = d i := by intro i; cases i; exact rfl; exact h
  haveI : ∀ i, IsOpenImmersion (j i) := by
    intro i; cases i; exact ‹IsOpenImmersion v›; exact ‹IsOpenImmersion u›
  have h₁ : ∀ i, IsFinite (d i) := by
    intro i; cases i; exact ‹IsFinite (v ≫ f)›; exact inferInstanceAs (IsFinite (𝟙 Y))
  have h₂ : ∀ i, Flat (d i) := by
    intro i; cases i; exact inferInstanceAs (Flat (v ≫ f)); exact inferInstanceAs (Flat (𝟙 Y))
  have h₃ : ∀ i, LocallyOfFinitePresentation (d i) := by
    intro i; cases i
    · exact inferInstanceAs (LocallyOfFinitePresentation (v ≫ f))
    · exact inferInstanceAs (LocallyOfFinitePresentation (𝟙 Y))
  have H : Nonempty (IsColimit (Cofan.mk P j)) := by
    apply nonempty_isColimit_cofanMk_of
    · rw [iSup_bool_eq]
      exact hc.sup_eq_top
    · intro i l hij
      cases i <;> cases l
      · exact (hij rfl).elim
      · exact hc.disjoint.symm
      · exact hc.disjoint
      · exact (hij rfl).elim
  rw [@base_sum Y X P n r Bool _ D q f j d e _ _ _ h₁ h₂ h₃ H.some z, Fintype.sum_bool]
  haveI : IsIso (pullback.fst q (d true)) :=
    inferInstanceAs (IsIso (pullback.fst q (𝟙 Y)))
  have eq : inv (pullback.fst q (d true)) ≫ basePiece q f j d e true = sectionMap f u q h := by
    apply pullback.hom_ext
    · rw [Category.assoc, basePiece_fst, IsIso.inv_hom_id]
      exact (pullback.lift_fst ..).symm
    · rw [Category.assoc, basePiece_snd, sectionMap, pullback.lift_snd]
      have ht : pullback.snd q (d true) = pullback.fst q (d true) ≫ q := by
        simpa only [Category.comp_id] using (pullback.condition (f := q) (g := 𝟙 Y)).symm
      rw [ht, ← Category.assoc, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [iso_tr, ← AddMonoidHom.comp_apply, ← rootsPullback_comp, eq]
  rfl

end
end ConjectureE.SheafLift.Purity
