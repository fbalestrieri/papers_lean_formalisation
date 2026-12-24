import ConjectureE.SheafLift.SupportedVanishing

/-! # Comparing resolutions on an étale subsite -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Restriction
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U T V W : X.Etale}
    {A : Ab X} {B : Ab U.left} (u : (etaleInverseImage U.hom).obj A ⟶ B)

abbrev localTest (h : Nonempty (T ⟶ U)) : U.left.Etale :=
  MorphismProperty.Over.mk ⊤ (Classical.choice h).left (etale_arrow _)

theorem localTest_comp (h : Nonempty (T ⟶ U)) : (localTest h).hom ≫ U.hom = T.hom :=
  MorphismProperty.Over.w _

abbrev compare (h : Nonempty (T ⟶ U)) : ChainMap A T B (localTest h) :=
  ChainMap.fromPull U.hom u (𝟙 T.left) ((Category.id_comp _).trans (localTest_comp h).symm)

variable [Mono U.hom]

abbrev along (hi : Nonempty (V ⟶ U)) (hj : Nonempty (T ⟶ U)) (a : V ⟶ T) :
    localTest hi ⟶ localTest hj :=
  MorphismProperty.Over.homMk a.left ((cancel_mono U.hom).mp (by
    rw [Category.assoc,localTest_comp,localTest_comp,MorphismProperty.Over.w]))

theorem square (hi : Nonempty (V ⟶ U)) (hj : Nonempty (T ⟶ U)) (a : V ⟶ T) :
    (compare u hi).Square (compare u hj) a (along hi hj a) :=
  ChainMap.square U.hom u _ _ _ _ a (along hi hj a)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem along_comp (hv : Nonempty (V ⟶ U)) (ht : Nonempty (T ⟶ U))
    (hw : Nonempty (W ⟶ U)) (f : V ⟶ T) (g : T ⟶ W) :
    along hv ht f ≫ along ht hw g = along hv hw (f ≫ g) :=
  MorphismProperty.Over.Hom.ext rfl

theorem refine_local (h : Nonempty (T ⟶ U)) {S : U.left.Etale} (b : S ⟶ localTest h) :
    ∃ (V : X.Etale) (a : V ⟶ T) (hv : Nonempty (V ⟶ U)) (i : localTest hv ⟶ S),
      i ≫ b = along hv h a ∧ Set.range b.left ⊆ Set.range a.left := by
  haveI := etale_arrow b
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (b.left ≫ T.hom)
    (show Etale (b.left ≫ T.hom) by haveI := T.prop; infer_instance)
  let a : V ⟶ T := MorphismProperty.Over.homMk b.left rfl
  have hv : Nonempty (V ⟶ U) := ⟨a ≫ Classical.choice h⟩
  have e : (𝟙 S.left) ≫ S.hom = (localTest hv).hom := by
    rw [Category.id_comp]
    apply (cancel_mono U.hom).mp
    rw [localTest_comp,← MorphismProperty.Over.w b,Category.assoc,localTest_comp]
    rfl
  refine ⟨V,a,hv,MorphismProperty.Over.homMk (𝟙 S.left) e,?_,Set.Subset.rfl⟩
  exact MorphismProperty.Over.Hom.ext (Category.id_comp _)

theorem covers_along {ι : Type} {S : ι → X.Etale}
    (ht : Nonempty (T ⟶ U)) (hs : ∀ i, Nonempty (S i ⟶ U))
    (a : ∀ i, S i ⟶ T) (hc : Covers a) : Covers (fun i => along (hs i) ht (a i)) :=
  fun x => hc x

omit [Mono U.hom] in
theorem lift_near {C : Ab X} (f : A ⟶ C) [Epi f] (x : Sec C T) (t : T.left) :
    ∃ (V : X.Etale) (i : V ⟶ T), t ∈ Set.range i.left ∧
      ∃ y : Sec A V, atTest f V y = res _ i x := by
  letI : Sheaf.IsLocallySurjective f :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{0} f).mpr inferInstance
  obtain ⟨W,j,w,⟨a,ha⟩,_,hw⟩ :=
    (etaleSieve_cover_iff _ _).mp (Presheaf.imageSieve_mem X.smallEtaleTopology f.hom x) t
  exact ⟨W,j,⟨w,hw⟩,a,ha⟩

omit [Mono U.hom] in
theorem step_near {x : Sec (one A) T} (hx : atTest (last A) T x = 0) (t : T.left) :
    ∃ (V : X.Etale) (i : V ⟶ T), t ∈ Set.range i.left ∧
      ∃ y : Sec (mid A) V, atTest (step A) V y = res _ i x := by
  obtain ⟨z,hz⟩ := exact_at (nextObj A) T x hx
  obtain ⟨V,i,ht,y,hy⟩ := lift_near (proj A) z t
  exact ⟨V,i,ht,y,by rw [step_apply,hy,natural,hz]⟩

end
end ConjectureE.SheafLift.Restriction
