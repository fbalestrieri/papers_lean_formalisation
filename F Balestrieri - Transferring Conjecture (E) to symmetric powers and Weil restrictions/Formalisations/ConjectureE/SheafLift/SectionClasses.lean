import ConjectureE.SheafLift.ResolutionMaps

/-! # When two representatives give the same cohomology class -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {A : Ab X} {B : Ab Y}

theorem shift_zero {M N : Ab X} (x : M ⟶ nextObj N)
    (h : shift (Ext.mk₀.{0} x) = 0) : ∃ y : M ⟶ mid N, y ≫ proj N = x := by
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ M (exact_row N) (Ext.mk₀.{0} x) rfl h
  obtain ⟨y,rfl⟩ := Ext.addEquiv₀.symm.surjective z
  refine ⟨y,Ext.addEquiv₀.symm.injective ?_⟩
  change (Ext.mk₀.{0} y).comp (Ext.mk₀ (proj N)) _ = _ at hz
  rw [Ext.mk₀_comp_mk₀] at hz
  exact hz

theorem class_zero {M : Ab X} (x : M ⟶ two A) (h : classOf.{0} x = 0) :
    ∃ y : M ⟶ one A, y ≫ last A = x := by
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ M (exact_row A)
    (shift (Ext.mk₀.{0} x)) rfl h
  apply shift_zero
  rw [← hz,Ext.eq_zero_of_injective z,Ext.zero_comp]

abbrev global (A : Ab X) := Sec A (Brauer.topTest X)
abbrev cohom (A : Ab X) (x : global (two A)) := classOf.{0} ((sections _).symm x)

theorem cohom_value (a : integers X ⟶ two A) :
    cohom A (value a (Brauer.topTest X)) = classOf.{0} a := by
  rw [cohom,← sections_apply,(sections _).symm_apply_apply]

theorem cohom_surjective (A : Ab X) :
    Function.Surjective (cohom A : global (two A) → Sheaf.H.{0} A 2) := by
  intro u
  obtain ⟨a,rfl⟩ := represented u
  exact ⟨_,cohom_value a⟩

theorem cohom_eq {x y : global (two A)} : cohom A x = cohom A y ↔ Lifts A (x-y) := by
  obtain ⟨a,rfl⟩ := (sections _).surjective x
  obtain ⟨b,rfl⟩ := (sections _).surjective y
  rw [sections_apply,sections_apply,cohom_value,cohom_value]
  constructor
  · intro h
    have H : classOf.{0} (a-b) = 0 := by
      unfold classOf shift at h ⊢
      rw [sub_eq_add_neg,Ext.mk₀_add,Ext.mk₀_neg,Ext.add_comp,Ext.neg_comp,Ext.add_comp,
        Ext.neg_comp,h,add_neg_cancel]
    obtain ⟨z,hz⟩ := class_zero (a-b) H
    exact ⟨value z _,by
      change value (z ≫ last A) _ = _
      rw [hz,← sections_apply,map_sub]
      rfl⟩
  · rintro ⟨z,hz⟩
    exact class_eq_of_lift z hz

theorem vanishing_first (h : Subsingleton (Sheaf.H.{0} A 1)) (x : global (one A))
    (hx : atTest (last A) _ x = 0) :
    ∃ b : global (mid A), atTest (step A) _ b = x := by
  obtain ⟨y,hy⟩ := exact_at (nextObj A) _ x hx
  obtain ⟨z,rfl⟩ := (sections _).surjective y
  obtain ⟨u,hu⟩ := shift_zero z (h.elim _ _)
  refine ⟨value u _,?_⟩
  rw [step_apply]
  change atTest (Injective.ι (nextObj A)) _ (value (u ≫ proj A) _) = _
  rw [hu]
  exact hy

end
end ConjectureE.SheafLift
