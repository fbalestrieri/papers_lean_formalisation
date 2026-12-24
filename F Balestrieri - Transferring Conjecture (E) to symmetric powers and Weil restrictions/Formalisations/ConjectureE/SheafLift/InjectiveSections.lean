import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-! # Injective abelian sheaves and compatible local equations -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

universe u v
variable {C : Type v} [Category.{u} C]
    {P I : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (s : ∀ X, P.obj X →+ I.obj X)

/-- The subgroup on which a collection of homomorphisms is natural. -/
def compatible (X : Cᵒᵖ) : AddSubgroup (P.obj X) where
  carrier := {x | ∀ ⦃Y : Cᵒᵖ⦄ (f : X ⟶ Y), s Y (P.map f x) = I.map f (s X x)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hx hy _ f => by rw [map_add,map_add,hx f,hy f,map_add,map_add]
  neg_mem' := fun hx _ f => by rw [map_neg,map_neg,hx f,map_neg,map_neg]

def part : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (compatible s X)
  map {X Y} f := AddCommGrpCat.ofHom (((P.map f).hom.comp (compatible s X).subtype).codRestrict
    (compatible s Y) (by
      intro x Z g
      change s Z (P.map g (P.map f x.val)) = I.map g (s Y (P.map f x.val))
      rw [x.property f,← ConcreteCategory.comp_apply,← P.map_comp,
        ← ConcreteCategory.comp_apply,← I.map_comp]
      exact x.property _))
  map_id X := by
    ext x
    change P.map (𝟙 X) x.val = _
    rw [P.map_id]; rfl
  map_comp f g := by
    ext x
    change P.map (f ≫ g) x.val = _
    rw [P.map_comp]; rfl

def partIncl : part s ⟶ P where
  app X := AddCommGrpCat.ofHom (compatible s X).subtype
  naturality _ _ _ := rfl

def partMap : part s ⟶ I where
  app X := AddCommGrpCat.ofHom ((s X).comp (compatible s X).subtype)
  naturality X Y f := by
    ext x
    exact (show ↥(compatible s X) from x).property f

instance : Mono (partIncl s) := by
  haveI : ∀ X, Mono ((partIncl s).app X) := fun X =>
    (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

/-- Injectivity gives a natural collection agreeing on all equations
already respected by pullbacks. No size assumption on the object set
of the site is needed. -/
theorem natural_extension [Injective I] :
    ∃ t : P ⟶ I, ∀ X (x : P.obj X), x ∈ compatible s X → t.app X x = s X x := by
  refine ⟨Injective.factorThru (partMap s) (partIncl s),fun X x hx => ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (Injective.comp_factorThru (partMap s) (partIncl s)) X) (⟨x,hx⟩ : compatible s X)

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]

theorem injective_underlying (F : Sheaf J AddCommGrpCat.{u}) [Injective F] : Injective F.obj :=
  (sheafificationAdjunction J _).map_injective F inferInstance

abbrev freeTest (T : C) := yoneda.obj T ⋙ AddCommGrpCat.free

theorem free_map {A B : Type u} (f : A → B) (x : A) :
    FreeAbelianGroup.map f (FreeAbelianGroup.of x) = FreeAbelianGroup.of (f x) :=
  FreeAbelianGroup.map_of _ _

theorem adjust [Injective I] (T : C) (a : ∀ (X : C), (X ⟶ T) → I.obj (op X)) :
    ∃ y : I.obj (op T), ∀ (X : C) (x z : X ⟶ T),
      (∀ (Y : C) (f : Y ⟶ X), a Y (f ≫ x) - a Y (f ≫ z) = I.map f.op (a X x - a X z)) →
      I.map x.op y - I.map z.op y = a X x - a X z := by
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
  refine ⟨y,fun X x z h => ?_⟩
  rw [he,he,← map_sub,ht]
  · simp [s]
  intro Y f
  change FreeAbelianGroup.lift (a Y.unop)
      (FreeAbelianGroup.map (fun v => f.unop ≫ v) (FreeAbelianGroup.of x - FreeAbelianGroup.of z)) =
    I.map f (FreeAbelianGroup.lift (a X) (FreeAbelianGroup.of x - FreeAbelianGroup.of z))
  simp only [map_sub,free_map,FreeAbelianGroup.lift_apply_of]
  simpa only [map_sub] using h Y.unop f.unop

/-- Sections of an injective sheaf extend along monomorphisms of tests. -/
theorem extend [Injective I] {U T : C} (i : U ⟶ T) [Mono i] (x : I.obj (op U)) :
    ∃ y : I.obj (op T), I.map i.op y = x := by
  classical
  let a (X : C) (f : X ⟶ T) : I.obj (op X) :=
    if h : ∃ g : X ⟶ U, g ≫ i = f then I.map h.choose.op x else 0
  have he {X : C} (g : X ⟶ U) : a X (g ≫ i) = I.map g.op x := by
    have h : ∃ j : X ⟶ U, j ≫ i = g ≫ i := ⟨g,rfl⟩
    rw [show a X (g ≫ i) = I.map h.choose.op x from dif_pos h,
      (cancel_mono i).mp h.choose_spec]
  let s (X : Cᵒᵖ) : (freeTest T).obj X →+ I.obj X := FreeAbelianGroup.lift (a X.unop)
  obtain ⟨t,ht⟩ := natural_extension (P := freeTest T) (I := I) s
  refine ⟨t.app (op T) (FreeAbelianGroup.of (𝟙 T)),?_⟩
  have aux : a U i = x := by
    simpa only [Category.id_comp,op_id,I.map_id,ConcreteCategory.id_apply] using he (𝟙 U)
  rw [← NatTrans.naturality_apply]
  have eq : (freeTest T).map i.op (FreeAbelianGroup.of (𝟙 T)) = FreeAbelianGroup.of i := by
    change FreeAbelianGroup.map (fun v => i ≫ v) _ = _
    rw [free_map,Category.comp_id]
  rw [eq,ht]
  · exact (FreeAbelianGroup.lift_apply_of _ _).trans aux
  intro Y f
  change FreeAbelianGroup.lift (a Y.unop)
      (FreeAbelianGroup.map (fun v => f.unop ≫ v) (FreeAbelianGroup.of i)) =
    I.map f (FreeAbelianGroup.lift (a U) (FreeAbelianGroup.of i))
  rw [free_map,FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,he,aux]
  rfl

/-- A one-cocycle on a Galois cover with coefficients in an injective
sheaf is a coboundary. We only require agreement on the stabilizers of
test arrows, allowing the empty test as well. -/
theorem solve [Injective I] {G : Type*} [Group G] {T : C} (r : G → (T ⟶ T))
    (r₁ : r 1 = 𝟙 T) (rm : ∀ g h, r (g*h) = r g ≫ r h)
    (z : G → I.obj (op T)) (hz : ∀ g h, z (g*h) = z g + I.map (r g).op (z h))
    (hs : ∀ (X : C) (x : X ⟶ T) g h, x ≫ r g = x ≫ r h →
      I.map x.op (z g) = I.map x.op (z h)) :
    ∃ b : I.obj (op T), ∀ g, I.map (r g).op b - b = z g := by
  classical
  let S {X : C} (x : X ⟶ T) := {y : X ⟶ T | ∃ g, y ≫ r g = x}
  have ne {X : C} (x : X ⟶ T) : (S x).Nonempty :=
    ⟨x,1,by rw [r₁,Category.comp_id]⟩
  let base {X : C} (x : X ⟶ T) := (ne x).choose
  have eq {X : C} (x : X ⟶ T) (g : G) : base (x ≫ r g) = base x := by
    have e : S (x ≫ r g) = S x := by
      ext y
      constructor
      · rintro ⟨h,hh⟩
        exact ⟨h * g⁻¹,by rw [rm,← Category.assoc,hh,Category.assoc,← rm,mul_inv_cancel,
          r₁,Category.comp_id]⟩
      rintro ⟨h,hh⟩
      exact ⟨h*g,by rw [rm,← Category.assoc,hh]⟩
    exact congrArg (fun s : {s : Set (X ⟶ T) // s.Nonempty} => s.property.choose)
      (show (⟨_,ne (x ≫ r g)⟩ : {s : Set (X ⟶ T) // s.Nonempty}) = ⟨_,ne x⟩ from Subtype.ext e)
  have lift (X : C) (x : X ⟶ T) : ∃ g, base x ≫ r g = x := (ne x).choose_spec
  choose t ht using lift
  let a (X : C) (x : X ⟶ T) := I.map (base x).op (z (t X x))
  have delta (X : C) (x : X ⟶ T) (g : G) :
      a X (x ≫ r g) - a X x = I.map x.op (z g) := by
    dsimp only [a]
    have he := ht X (x ≫ r g)
    rw [eq] at he ⊢
    rw [hs X (base x) _ (t X x * g) (by rw [he,rm,← Category.assoc,ht]),hz,map_add,
      add_sub_cancel_left,← ConcreteCategory.comp_apply,← I.map_comp,← op_comp,ht]
  obtain ⟨b,hb⟩ := adjust T a
  refine ⟨b,fun g => ?_⟩
  have h := hb T (𝟙 T ≫ r g) (𝟙 T) (by
    intro Y f
    rw [← Category.assoc,delta,delta,op_id,I.map_id,ConcreteCategory.id_apply,Category.comp_id])
  rw [delta,Category.id_comp,op_id,I.map_id,ConcreteCategory.id_apply,ConcreteCategory.id_apply] at h
  exact h

end
end ConjectureE.SheafLift
