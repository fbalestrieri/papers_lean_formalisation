import ConjectureE.SheafLift.TriangleMatching

/-! # Preserving differences of local lifts when descending a geometric chart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

universe u v
variable {C : Type v} [Category.{u} C]
theorem adjust_two {I : Cᵒᵖ ⥤ AddCommGrpCat.{u}} [Injective I] (T : C)
    (a : ∀ (X : C), (X ⟶ T) → I.obj (op X)) :
    ∃ y : I.obj (op T), ∀ (X : C) (x z : X ⟶ T) (d : I.obj (op X)),
      (∀ (Y : C) (f : Y ⟶ X), a Y (f ≫ x) - a Y (f ≫ z) = I.map f.op d) →
      I.map x.op y - I.map z.op y = d := by
  let s (X : Cᵒᵖ) : (freeTest T).obj X →+ I.obj X := FreeAbelianGroup.lift (a X.unop)
  obtain ⟨t,ht⟩ := natural_extension (P := freeTest T) (I := I) s
  let y := t.app (op T) (FreeAbelianGroup.of (𝟙 T))
  have he {X : C} (x : X ⟶ T) : I.map x.op y = t.app (op X) (FreeAbelianGroup.of x) := by
    dsimp only [y]
    rw [← NatTrans.naturality_apply]
    have eq : (freeTest T).map x.op (FreeAbelianGroup.of (𝟙 T)) = FreeAbelianGroup.of x := by
      change FreeAbelianGroup.map (fun v => x ≫ v) _ = _
      rw [free_map,Category.comp_id]
    rw [eq]
  refine ⟨y,fun X x z d h => ?_⟩
  have hd : a X x - a X z = d := by
    simpa only [Category.id_comp,op_id,I.map_id,ConcreteCategory.id_apply] using h X (𝟙 X)
  rw [he,he,← map_sub,ht]
  · simpa [s] using hd
  intro Y f
  change FreeAbelianGroup.lift (a Y.unop)
      (FreeAbelianGroup.map (fun v => f.unop ≫ v)
        (FreeAbelianGroup.of x - FreeAbelianGroup.of z)) =
    I.map f (FreeAbelianGroup.lift (a X)
      (FreeAbelianGroup.of x - FreeAbelianGroup.of z))
  simp only [map_sub,free_map,FreeAbelianGroup.lift_apply_of]
  rw [← map_sub,hd]
  exact h Y.unop f.unop

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt

theorem match_pairs (C : ChartAt p E) (v : Sec (mid (mu _ n)) C.V) :
    ∃ w : Sec (mid (mu X n)) C.T, ∀ {D : ChartAt p E} (a c : Arrow D C) (x : Sec (mu X n) D.T),
      res _ a.high v - res _ c.high v =
        atTest (Injective.ι (mu _ n)) _ ((D.map n).coeff x) →
      res _ a.low w - res _ c.low w = atTest (Injective.ι (mu X n)) _ x := by
  haveI := injective_underlying (mid (mu X n))
  obtain ⟨w,hw⟩ := adjust_two (I := (mid (mu X n)).obj) C.T (trial (C := C) v)
  refine ⟨w,fun {D} a c x h => hw D.T a.low c.low _ ?_⟩
  intro U f
  let s := f ≫ D.proj
  let l : Arrow (above s) D := aboveArrow s f rfl
  change trial v U (l.comp a).low - trial v U (l.comp c).low =
    res _ l.low (atTest (Injective.ι (mu X n)) _ x)
  rw [trial_arrow v (l.comp a),trial_arrow v (l.comp c)]
  erw [← map_sub,← natural]
  have z : res _ (l.comp a).high v - res _ (l.comp c).high v =
      atTest (Injective.ι (mu _ n)) _ (((above s).map n).coeff (res _ l.low x)) := by
    have H := congrArg (res (mid (mu _ n)) l.high) h
    rw [map_sub,res_comp,res_comp,← natural,← (l.square n).coeff] at H
    exact H
  rw [z]
  exact (retract_coeff (above s) n).choose_spec _

end ChartAt

end
end ConjectureE.SheafLift
