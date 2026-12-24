import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Coefficient maps under the base-change mate

The comparison between the two direct-image composites has a mate mixing
inverse and direct images. Transposing the squares for the unit sheaf and
the constant sheaf gives the endpoint identities needed for Yoneda Ext.
-/
open CategoryTheory
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C D E J : Type*} [Category* C] [Category* D] [Category* E] [Category* J]
    {L : C ⥤ D} {R : D ⥤ C} {P : E ⥤ J} {S : J ⥤ E} {F : C ⥤ E} {G : D ⥤ J}
    (l : L ⊣ R) (p : P ⊣ S) (α : R ⋙ F ⟶ G ⋙ S)

/-- The mate of the comparison of the two direct images. -/
abbrev pullPushMate : F ⋙ P ⟶ L ⋙ G :=
  ((mateEquiv l p).symm (TwoSquare.mk _ _ _ _ α)).natTrans

private theorem transpose_mate {A : C} {B : D} (h : L.obj A ⟶ B) :
    p.homEquiv _ _ ((pullPushMate l p α).app A ≫ G.map h) =
      F.map (l.homEquiv _ _ h) ≫ α.app B := by
  have hu := unit_mateEquiv_symm l p (TwoSquare.mk _ _ _ _ α) A
  change F.map (l.unit.app A) ≫ α.app (L.obj A) = p.unit.app (F.obj A) ≫ S.map ((pullPushMate l p α).app A) at hu
  have hn := α.naturality h
  change F.map (R.map h) ≫ α.app B = α.app (L.obj A) ≫ S.map (G.map h) at hn
  erw [p.homEquiv_naturality_right, Adjunction.homEquiv_unit, ← hu, Category.assoc, ← hn,
    Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]

/-- Transpose the square for the norm on the sheaf of units. -/
theorem mate_norm_square {A : C} {B : D} {U : E} {V : J}
    (h : L.obj A ⟶ B) (g : P.obj U ⟶ V) (n : F.obj A ⟶ U) (n' : G.obj B ⟶ V)
    (comm : n ≫ p.homEquiv _ _ g = F.map (l.homEquiv _ _ h) ≫ α.app B ≫ S.map n') :
    P.map n ≫ g = (pullPushMate l p α).app A ≫ G.map h ≫ n' := by
  apply (p.homEquiv _ _).injective
  calc
    _ = n ≫ p.homEquiv _ _ g := p.homEquiv_naturality_left n g
    _ = (F.map (l.homEquiv _ _ h) ≫ α.app B) ≫ S.map n' := comm.trans (Category.assoc _ _ _).symm
    _ = p.homEquiv _ _ (((pullPushMate l p α).app A ≫ G.map h) ≫ n') := by
      rw [← transpose_mate l p α h]
      exact (p.homEquiv_naturality_right _ n').symm
    _ = _ := congrArg (p.homEquiv _ _) (Category.assoc _ _ _)

/-- Transpose the diagonal on the constant sheaves, using the canonical
inverse-image isomorphisms at the two ends of the square. -/
theorem mate_constant_square {A : C} {B : D} {U : E} {V : J}
    (h : L.obj A ≅ B) (g : P.obj U ≅ V) (d : U ⟶ F.obj A) (d' : V ⟶ G.obj B)
    (comm : d ≫ F.map (l.homEquiv _ _ h.hom) ≫ α.app B = p.homEquiv _ _ g.hom ≫ S.map d') :
    (g.inv ≫ P.map d) ≫ (pullPushMate l p α).app A = d' ≫ G.map h.inv := by
  apply (cancel_epi g.hom).mp
  apply (cancel_mono (G.map h.hom)).mp
  change (g.hom ≫ (g.inv ≫ P.map d) ≫ (pullPushMate l p α).app A) ≫ G.map h.hom =
    (g.hom ≫ d' ≫ G.map h.inv) ≫ G.map h.hom
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, Category.assoc, ← G.map_comp, h.inv_hom_id, G.map_id, Category.comp_id]
  apply (p.homEquiv _ _).injective
  erw [p.homEquiv_naturality_left, transpose_mate, p.homEquiv_naturality_right, comm]

end
end ConjectureEGeometry.EtaleBrauer
