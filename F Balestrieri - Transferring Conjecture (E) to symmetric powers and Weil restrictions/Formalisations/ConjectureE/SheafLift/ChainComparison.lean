import ConjectureE.SheafLift.SectionClasses

/-! # Comparison of natural maps on resolutions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {A : Ab X} {B : Ab Y} (p : Y ⟶ X)

theorem homotopy (f : mid A ⟶ (etaleDirectImage p).obj (mid B))
    (g : one A ⟶ (etaleDirectImage p).obj (one B))
    (h : two A ⟶ (etaleDirectImage p).obj (two B))
    (hf : Injective.ι A ≫ f = 0)
    (hg : step A ≫ g = f ≫ (etaleDirectImage p).map (step B))
    (hh : last A ≫ h = g ≫ (etaleDirectImage p).map (last B)) :
    ∃ b : two A ⟶ (etaleDirectImage p).obj (one B), b ≫ (etaleDirectImage p).map (last B) = h := by
  let D := etaleDirectImage p
  haveI : Injective (D.obj (mid B)) := (etaleAdj p).map_injective _ inferInstance
  let a := cokernel.desc (Injective.ι A) f hf
  let t := Injective.factorThru a (Injective.ι (nextObj A))
  have he : step A ≫ t = f := by
    rw [step,Category.assoc,Injective.comp_factorThru,cokernel.π_desc]
  have hz : Injective.ι (nextObj A) ≫ (g - t ≫ D.map (step B)) = 0 := by
    apply (cancel_epi (proj A)).mp
    rw [comp_zero,← Category.assoc,Preadditive.comp_sub,← Category.assoc]
    change step A ≫ g - (step A ≫ t) ≫ _ = 0
    rw [hg,he,sub_self]
  refine ⟨cokernel.desc _ _ hz,?_⟩
  apply (cancel_epi (last A)).mp
  have e : last A ≫ cokernel.desc _ _ hz = _ := cokernel.π_desc _ _ _
  rw [← Category.assoc,e,hh,Preadditive.sub_comp,Category.assoc]
  have hzero : D.map (step B) ≫ D.map (last B) = 0 := by
    rw [← D.map_comp,step,last,proj,Category.assoc,cokernel.condition,comp_zero]
    exact D.map_zero _ _
  rw [hzero,comp_zero,sub_zero]

abbrev changed (T : X.Etale) := (etaleBaseChange p).obj T
abbrev changeMap {T U : X.Etale} (a : T ⟶ U) := (etaleBaseChange p).map a

def toDirect (F : ∀ T : X.Etale, Sec A T →+ Sec B (changed p T))
    (h : ∀ {T U : X.Etale} (a : T ⟶ U) (x : Sec A U),
      F T (res A a x) = res B (changeMap p a) (F U x)) :
    A ⟶ (etaleDirectImage p).obj B :=
  ⟨{ app := fun T => AddCommGrpCat.ofHom (F T.unop)
     naturality := fun _ _ f => by
       apply AddCommGrpCat.ext
       exact h f.unop }⟩

theorem hom_ext {M N : Ab X} {l m : M ⟶ N}
    (h : ∀ T x, atTest l T x = atTest m T x) : l = m :=
  Sheaf.hom_ext (NatTrans.ext (funext fun T => AddCommGrpCat.ext (h T.unop)))

theorem compare_natural (F H : ∀ T, ChainMap A T B (changed p T))
    (hf : ∀ {T U : X.Etale} (a : T ⟶ U), (F T).Square (F U) a (changeMap p a))
    (hh : ∀ {T U : X.Etale} (a : T ⟶ U), (H T).Square (H U) a (changeMap p a))
    (he : ∀ T x, (F T).coeff x = (H T).coeff x) (T : X.Etale) (x : Sec (two A) T) :
    Lifts B ((F T).second x - (H T).second x) := by
  let f := toDirect (A := mid A) (B := mid B) p (fun T => (F T).zero - (H T).zero)
    (fun a z => by rw [AddMonoidHom.sub_apply,(hf a).zero,(hh a).zero,
      AddMonoidHom.sub_apply,map_sub])
  let g := toDirect (A := one A) (B := one B) p (fun T => (F T).first - (H T).first)
    (fun a z => by rw [AddMonoidHom.sub_apply,(hf a).first,(hh a).first,
      AddMonoidHom.sub_apply,map_sub])
  let h := toDirect (A := two A) (B := two B) p (fun T => (F T).second - (H T).second)
    (fun a z => by rw [AddMonoidHom.sub_apply,(hf a).second,(hh a).second,
      AddMonoidHom.sub_apply,map_sub])
  have e : Injective.ι A ≫ f = 0 := by
    apply hom_ext
    intro U u
    change (F U).zero (atTest (Injective.ι A) _ u) - (H U).zero (atTest (Injective.ι A) _ u) = 0
    rw [(F U).inc,(H U).inc,he,sub_self]
  have e' : step A ≫ g = f ≫ (etaleDirectImage p).map (step B) := by
    apply hom_ext
    intro U u
    change (F U).first (atTest (step A) _ u) - (H U).first (atTest (step A) _ u) =
      atTest (step B) _ ((F U).zero u - (H U).zero u)
    rw [(F U).step_comm,(H U).step_comm,map_sub]
  have e'' : last A ≫ h = g ≫ (etaleDirectImage p).map (last B) := by
    apply hom_ext
    intro U u
    change (F U).second (atTest (last A) _ u) - (H U).second (atTest (last A) _ u) =
      atTest (last B) _ ((F U).first u - (H U).first u)
    rw [(F U).last_comm,(H U).last_comm,map_sub]
  obtain ⟨b,hb⟩ := homotopy p f g h e e' e''
  exact ⟨atTest b T x,congrArg (fun m => atTest m T x) hb⟩

end
end ConjectureE.SheafLift
