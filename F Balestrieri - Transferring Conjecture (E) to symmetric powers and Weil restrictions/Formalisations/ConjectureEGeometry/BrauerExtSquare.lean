import ConjectureEGeometry.BrauerFunctorExt

/-! # Comparing two composites on cohomology

A natural transformation between two composites of exact functors induces
the same map on Ext after identifying their source and target coefficients
by the two endpoint squares. The intermediate categories may differ.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ConjectureEGeometry.EtaleBrauer
universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [HasExt.{w} D']
  {E : Type u₄} [Category.{v₄} E] [Abelian E] [HasExt.{w} E]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Naturality for two iterated operations on Ext, allowing changes of both
coefficients after each functor. The transformation need not be invertible. -/
theorem transport_ext_square (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ D') (K : D' ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] [K.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (τ : F ⋙ G ⟶ H ⋙ K) {A B : C} {U V : D} {U' V' : D'} {M N : E} {n : ℕ}
    (e : Ext.{w} A B n)
    (a : U ⟶ F.obj A) (b : F.obj B ⟶ V) (a' : M ⟶ G.obj U) (b' : G.obj V ⟶ N)
    (c : U' ⟶ H.obj A) (d : H.obj B ⟶ V') (c' : M ⟶ K.obj U') (d' : K.obj V' ⟶ N)
    (ha : (a' ≫ G.map a) ≫ τ.app A = c' ≫ K.map c)
    (hb : G.map b ≫ b' = τ.app B ≫ K.map d ≫ d') :
    extPost (extPre a' ((extPost (extPre a (e.mapExactFunctor F)) b).mapExactFunctor G)) b' =
      extPost (extPre c' ((extPost (extPre c (e.mapExactFunctor H)) d).mapExactFunctor K)) d' := by
  calc
    _ = extPost (extPre (a' ≫ G.map a) (e.mapExactFunctor (F ⋙ G))) (G.map b ≫ b') :=
      (transport_ext_comp F G (F ⋙ G) (𝟙 _) e a b a' b' _ _ (by simp) (by simp)).symm
    _ = _ := transport_ext_comp H K (F ⋙ G) τ e c d c' d' _ _ ha hb

end ConjectureEGeometry.EtaleBrauer
