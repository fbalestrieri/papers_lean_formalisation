import ConjectureE.SheafLift.InjectiveValues

/-! # Restriction of injective presheaves to a slice site -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace ConjectureE.SheafLift.SliceTest
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

universe u v
variable {C : Type v} [Category.{u} C]
    {U : C} {P Q : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}} {I : Cᵒᵖ ⥤ AddCommGrpCat.{u}}

abbrev components (P : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : C) (i : V ⟶ U) :=
  P.obj (op (Over.mk i))

abbrev liftOver {V W : C} (f : W ⟶ V) (i : V ⟶ U) :
    Over.mk (f ≫ i) ⟶ Over.mk i := Over.homMk f rfl

def restrictionMap {V W : C} (P : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) (f : W ⟶ V) :
    ∐ components P V ⟶ ∐ components P W :=
  Sigma.desc (fun i => P.map (liftOver f i).op ≫ Sigma.ι (components P W) (f ≫ i))

@[reassoc] theorem inclusion_map {V W : C} (f : W ⟶ V) (i : V ⟶ U) (j : W ⟶ U)
    (e : f ≫ i = j) :
    Sigma.ι (components P V) i ≫ restrictionMap P f =
      P.map (Over.homMk (U := Over.mk j) (V := Over.mk i) f e).op ≫
        Sigma.ι (components P W) j := by
  subst j
  exact Sigma.ι_desc ..

/-- Sum over all maps into the object defining the slice. -/
def extend (P : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := ∐ components P V.unop
  map f := restrictionMap P f.unop
  map_id V := by
    apply Sigma.hom_ext
    intro i
    rw [unop_id,inclusion_map _ _ _ (Category.id_comp i),Category.comp_id]
    change P.map (𝟙 _) ≫ _ = _
    rw [P.map_id,Category.id_comp]
  map_comp f g := by
    apply Sigma.hom_ext
    intro i
    rw [unop_comp,inclusion_map _ _ _ (Category.assoc ..),
      inclusion_map_assoc _ _ _ rfl,inclusion_map _ _ _ rfl,
      ← Category.assoc (P.map _),← P.map_comp]
    rfl

def extendMap (m : P ⟶ Q) : extend P ⟶ extend Q where
  app V := Sigma.desc fun i => m.app (op (Over.mk i)) ≫ Sigma.ι (components Q V.unop) i
  naturality V W f := by
    apply Sigma.hom_ext
    intro i
    change _ ≫ restrictionMap P _ ≫ _ = _ ≫ _ ≫ restrictionMap Q _
    rw [inclusion_map_assoc _ _ _ rfl,Sigma.ι_desc,m.naturality_assoc,
      Sigma.ι_desc_assoc,Category.assoc (m.app _),inclusion_map _ _ _ rfl]

instance extendMap_mono (m : P ⟶ Q) [Mono m] : Mono (extendMap m) := by
  suffices ∀ V, Mono ((extendMap m).app V) from NatTrans.mono_of_mono_app _
  intro V
  let t : Discrete.functor (components P V.unop) ⟶ Discrete.functor (components Q V.unop) :=
    Discrete.natTrans (fun i => m.app (op (Over.mk i.as)))
  haveI : ∀ i, Mono (t.app i) := fun i =>
    inferInstanceAs (Mono (m.app (op (Over.mk i.as))))
  haveI : Mono t := NatTrans.mono_of_mono_app t
  have he : (extendMap m).app V = colim.map t := by
    apply Sigma.hom_ext
    intro i
    unfold extendMap
    dsimp only
    rw [Sigma.ι_desc]
    exact (colimit.ι_map t (Discrete.mk i)).symm
  rw [he]
  infer_instance

def fromSlice (l : P ⟶ (Over.forget U).op ⋙ I) : extend P ⟶ I where
  app V := Sigma.desc fun i => l.app (op (Over.mk i))
  naturality V W f := by
    apply Sigma.hom_ext
    intro i
    change _ ≫ restrictionMap P _ ≫ _ = _
    rw [inclusion_map_assoc _ _ _ rfl,Sigma.ι_desc,Sigma.ι_desc_assoc,l.naturality]
    rfl

def toSlice (l : extend P ⟶ I) : P ⟶ (Over.forget U).op ⋙ I where
  app V := Sigma.ι (components P V.unop.left) V.unop.hom ≫ l.app (op V.unop.left)
  naturality V W f := by
    change _ = (_ ≫ l.app (op V.unop.left)) ≫ I.map f.unop.left.op
    rw [Category.assoc,← l.naturality]
    change _ = _ ≫ restrictionMap P f.unop.left ≫ _
    rw [inclusion_map_assoc _ _ _ (Over.w f.unop)]
    rfl

theorem over_injective (I : Cᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective I] (U : C) :
    Injective ((Over.forget U).op ⋙ I) where
  factors {P Q} g f _ := by
    obtain ⟨l,hl⟩ := Injective.factors (fromSlice g) (extendMap f)
    refine ⟨toSlice l,?_⟩
    apply NatTrans.ext
    funext V
    have e := congrArg (Sigma.ι (components P V.unop.left) V.unop.hom ≫ ·)
      (NatTrans.congr_app hl (op V.unop.left))
    change _ ≫ (Sigma.desc _ ≫ _) = _ ≫ Sigma.desc _ at e
    rw [Sigma.ι_desc_assoc,Sigma.ι_desc,Category.assoc] at e
    exact e

end
end ConjectureE.SheafLift.SliceTest
