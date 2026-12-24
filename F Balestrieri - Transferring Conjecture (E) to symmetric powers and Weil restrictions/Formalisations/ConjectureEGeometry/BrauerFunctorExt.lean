import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! # Exact functors on Ext

Dimension shifting expresses a positive-degree class as a Yoneda product
with the class of a short exact sequence. This shows directly that the
Ext maps induced by exact functors respect identities, composites and
natural transformations. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace ConjectureEGeometry.EtaleBrauer
universe w v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w} E]

private theorem byExtensions (X : C) (P : ∀ (Y : C) (n : ℕ), Ext.{w} X Y n → Prop)
    (base : ∀ (Y : C) (f : X ⟶ Y), P Y 0 (Ext.mk₀ f))
    (step : ∀ (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) (a : Ext X S.X₃ n),
      P S.X₃ n a → P S.X₁ (n+1) (a.comp hS.extClass rfl))
    (Y : C) (n : ℕ) (a : Ext X Y n) : P Y n a := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective a
    exact base Y f
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι Y))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι Y) }
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ X hS a (Ext.eq_zero_of_injective _) (n₀ := n) rfl
    rw [← hb]
    exact step S hS n b (ih _ b)

/-- The identity exact functor fixes all Ext classes. -/
theorem mapExt_id {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) : a.mapExactFunctor (𝟭 C) = a := by
  apply byExtensions X (fun Y n a => a.mapExactFunctor (𝟭 C) = a) _ _ Y n a
  · intro Y f
    exact Ext.mapExactFunctor_mk₀ _ _
  · intro S hS m b ih
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    rfl

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Applying the composite exact functor induces the composite on Ext. -/
theorem mapExt_comp (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) :
    a.mapExactFunctor (F ⋙ G) = (a.mapExactFunctor F).mapExactFunctor G := by
  apply byExtensions X (fun Y n a => a.mapExactFunctor (F ⋙ G) = (a.mapExactFunctor F).mapExactFunctor G) _ _ Y n a
  · intro Y f
    simp only [Ext.mapExactFunctor_mk₀, Functor.comp_map]
    rfl
  · intro S hS m b ih
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    erw [Ext.mapExactFunctor_extClass G (hS.map_of_exact F)]
    rfl

/-- Naturality of Ext under a transformation between two exact functors. -/
theorem mapExt_naturality (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)
    {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) :
    (a.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (n.add_zero) =
      (Ext.mk₀ (τ.app X)).comp (a.mapExactFunctor G) (Nat.zero_add n) := by
  apply byExtensions X (fun Y n a =>
    (a.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (n.add_zero) =
      (Ext.mk₀ (τ.app X)).comp (a.mapExactFunctor G) (Nat.zero_add n)) _ _ Y n a
  · intro Y f
    simp only [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, τ.naturality]
  · intro S hS m b ih
    have trans : (hS.map_of_exact F).extClass.comp (Ext.mk₀ (τ.app S.X₁)) (add_zero 1) =
        (Ext.mk₀ (τ.app S.X₃)).comp (hS.map_of_exact G).extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) (hS.map_of_exact G) (S.mapNatTrans τ)
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.comp_assoc_of_third_deg_zero]
    erw [trans, ← Ext.comp_assoc_of_second_deg_zero, ih, Ext.comp_assoc]
    all_goals omega

noncomputable section
omit [EnoughInjectives C]
abbrev extPre {A B C' : C} {n : ℕ} (a : A ⟶ B) (e : Ext.{w} B C' n) : Ext.{w} A C' n := (Ext.mk₀ a).comp e (Nat.zero_add n)
abbrev extPost {A B C' : C} {n : ℕ} (e : Ext.{w} A B n) (b : B ⟶ C') : Ext.{w} A C' n := e.comp (Ext.mk₀ b) n.add_zero
lemma pre_pre {A B C' D' : C} {n : ℕ} (a : A ⟶ B) (b : B ⟶ C') (e : Ext.{w} C' D' n) :
    extPre a (extPre b e) = extPre (a ≫ b) e := Ext.mk₀_comp_mk₀_assoc a b e
lemma post_post {A B C' D' : C} {n : ℕ} (e : Ext.{w} A B n) (a : B ⟶ C') (b : C' ⟶ D') :
    extPost (extPost e a) b = extPost e (a ≫ b) := by
  unfold extPost
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
lemma pre_post {A B C' D' : C} {n : ℕ} (a : A ⟶ B) (e : Ext.{w} B C' n) (b : C' ⟶ D') :
    extPre a (extPost e b) = extPost (extPre a e) b := (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
lemma map_pre (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B C' : C} {n : ℕ} (a : A ⟶ B) (e : Ext.{w} B C' n) :
    (extPre a e).mapExactFunctor F = extPre (F.map a) (e.mapExactFunctor F) := by
  rw [extPre, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
lemma map_post (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B C' : C} {n : ℕ} (e : Ext.{w} A B n) (b : B ⟶ C') :
    (extPost e b).mapExactFunctor F = extPost (e.mapExactFunctor F) (F.map b) := by
  rw [extPost, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
lemma transport_ext [EnoughInjectives C] (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) {A B : C} {U V : D} {n : ℕ} (e : Ext.{w} A B n)
    {a : U ⟶ F.obj A} {a' : U ⟶ G.obj A} {b : F.obj B ⟶ V} {b' : G.obj B ⟶ V}
    (ha : a ≫ τ.app A = a') (hb : b = τ.app B ≫ b') :
    extPost (extPre a (e.mapExactFunctor F)) b = extPost (extPre a' (e.mapExactFunctor G)) b' := by
  have t : extPost (e.mapExactFunctor F) (τ.app B) = extPre (τ.app A) (e.mapExactFunctor G) := mapExt_naturality F G τ e
  rw [hb, ← post_post, ← pre_post, t, pre_pre, ha]
/-- Composition with specified morphisms at the two ends of an extension. -/
lemma transport_ext_comp [EnoughInjectives C] (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : H ⟶ F ⋙ G) {A B : C} {U V : D} {M N : E} {n : ℕ} (e : Ext.{w} A B n)
    (a : U ⟶ F.obj A) (b : F.obj B ⟶ V) (a' : M ⟶ G.obj U) (b' : G.obj V ⟶ N)
    (i : M ⟶ H.obj A) (j : H.obj B ⟶ N)
    (hi : i ≫ τ.app A = a' ≫ G.map a) (hj : j = τ.app B ≫ G.map b ≫ b') :
    extPost (extPre i (e.mapExactFunctor H)) j =
      extPost (extPre a' ((extPost (extPre a (e.mapExactFunctor F)) b).mapExactFunctor G)) b' := by
  let e' := (e.mapExactFunctor F).mapExactFunctor G
  calc
    _ = extPost (extPre (a' ≫ G.map a) (e.mapExactFunctor (F ⋙ G))) (G.map b ≫ b') :=
      transport_ext H (F ⋙ G) τ e hi hj
    _ = extPost (extPre (a' ≫ G.map a) e') (G.map b ≫ b') :=
      congrArg (fun x => extPost (extPre (a' ≫ G.map a) x) (G.map b ≫ b')) (mapExt_comp F G e)
    _ = _ := by
      rw [map_post G (extPre a (e.mapExactFunctor F)) b, map_pre G a (e.mapExactFunctor F),
        pre_post a' (extPre (G.map a) e') (G.map b), pre_pre a' (G.map a) e',
        post_post (extPre (a' ≫ G.map a) e') (G.map b) b']

end

end ConjectureEGeometry.EtaleBrauer
