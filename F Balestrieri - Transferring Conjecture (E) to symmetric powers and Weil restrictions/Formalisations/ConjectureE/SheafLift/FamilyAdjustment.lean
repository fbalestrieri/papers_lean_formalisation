import ConjectureE.SheafLift.InjectiveSections

/-! # Simultaneous adjustment of a family of sections of an injective sheaf -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v
variable {C : Type v} [Category.{u} C] {ι : Type u} (T : ι → C)
    {I : Cᵒᵖ ⥤ AddCommGrpCat.{u}}

abbrev Tags (X : C) := Σ i, X ⟶ T i

abbrev pullTag {T : ι → C} {X Y : C} (f : Y ⟶ X) (x : Tags T X) : Tags T Y :=
  ⟨x.1,f ≫ x.2⟩

def tags : Cᵒᵖ ⥤ Type u where
  obj X := Tags T X.unop
  map f := TypeCat.ofHom (pullTag f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    change pullTag (𝟙 X.unop) x = x
    simp [pullTag]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change pullTag (g.unop ≫ f.unop) x = pullTag g.unop (pullTag f.unop x)
    simp [pullTag]

theorem adjust_family [Injective I] (a : ∀ X : C, Tags T X → I.obj (op X)) :
    ∃ y : ∀ i, I.obj (op (T i)), ∀ (X : C) (x z : Tags T X),
      (∀ (Y : C) (f : Y ⟶ X), a Y (pullTag f x) - a Y (pullTag f z) =
        I.map f.op (a X x - a X z)) →
      I.map x.2.op (y x.1) - I.map z.2.op (y z.1) = a X x - a X z := by
  let P := tags T ⋙ AddCommGrpCat.free
  let s (X : Cᵒᵖ) : P.obj X →+ I.obj X := FreeAbelianGroup.lift (a X.unop)
  obtain ⟨t,ht⟩ := natural_extension (P := P) (I := I) s
  let y (i : ι) := t.app (op (T i)) (FreeAbelianGroup.of (⟨i,𝟙 _⟩ : Tags T _))
  have he {X : C} (x : Tags T X) :
      I.map x.2.op (y x.1) = t.app (op X) (FreeAbelianGroup.of x) := by
    dsimp only [y]
    rw [← NatTrans.naturality_apply]
    have eq : P.map x.2.op (FreeAbelianGroup.of (⟨x.1,𝟙 _⟩ : Tags T _)) =
        FreeAbelianGroup.of x := by
      change FreeAbelianGroup.map (pullTag x.2) _ = _
      rw [free_map]
      simp [pullTag]
    rw [eq]
  refine ⟨y,fun X x z h => ?_⟩
  rw [he,he,← map_sub,ht]
  · change FreeAbelianGroup.lift (a X) (FreeAbelianGroup.of x - FreeAbelianGroup.of z) = _
    rw [map_sub,FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of]
  intro Y f
  change FreeAbelianGroup.lift (a Y.unop)
      (FreeAbelianGroup.map (pullTag f.unop) (FreeAbelianGroup.of x - FreeAbelianGroup.of z)) =
    I.map f (FreeAbelianGroup.lift (a X) (FreeAbelianGroup.of x - FreeAbelianGroup.of z))
  simp only [map_sub,free_map,FreeAbelianGroup.lift_apply_of]
  simpa only [map_sub] using h Y.unop f.unop

end
end ConjectureE.SheafLift
