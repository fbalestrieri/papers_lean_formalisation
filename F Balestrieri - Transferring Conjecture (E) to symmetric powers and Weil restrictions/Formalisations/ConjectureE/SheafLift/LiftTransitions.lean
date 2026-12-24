import ConjectureE.SheafLift.LocalLiftModel

/-! # Cartesian transitions between local models of a torsor -/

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

variable {X : Scheme.{0}} {U V R Y : X.Etale} {A : Ab X}

namespace LiftModel

variable {z : global (nextObj A)} (M : LiftModel z U) (N : LiftModel z V) (P : LiftModel z R)

def restrict (f : V ⟶ U) : LiftModel z V where
  T := pullback M.l f
  l := pullback.snd M.l f
  finite := MorphismProperty.of_isPullback (P := @IsFinite) (left_square M.l f) M.finite
  surjective := MorphismProperty.of_isPullback (P := @Surjective) (left_square M.l f) M.surjective
  x := res _ (pullback.fst M.l f) M.x
  eq := by rw [natural,M.eq,onTest_res]
  universal := by
    intro T g v hv
    obtain ⟨r,⟨hr,hr'⟩,uniq⟩ := M.universal (g ≫ f) v hv
    refine ⟨pullback.lift r g hr,⟨pullback.lift_snd ..,by rw [res_comp,pullback.lift_fst,hr']⟩,?_⟩
    rintro a ⟨ha,e⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply uniq
      exact ⟨by rw [Category.assoc,pullback.condition,← Category.assoc,ha],by rwa [← res_comp]⟩
    · rw [ha,pullback.lift_snd]

theorem hom_ext {a b : Y ⟶ M.T} (e : a ≫ M.l = b ≫ M.l) (h : res _ a M.x = res _ b M.x) :
    a = b :=
  (M.universal (b ≫ M.l) (res _ b M.x) (by rw [natural,M.eq,onTest_res])).unique
    ⟨e,h⟩ ⟨rfl,rfl⟩

def transition (f : U ⟶ V) : M.T ⟶ N.T :=
  (N.universal (M.l ≫ f) M.x M.eq).choose

theorem trans_l (f : U ⟶ V) : M.transition N f ≫ N.l = M.l ≫ f :=
  (N.universal (M.l ≫ f) M.x M.eq).choose_spec.1.1

theorem trans_x (f : U ⟶ V) : res _ (M.transition N f) N.x = M.x :=
  (N.universal (M.l ≫ f) M.x M.eq).choose_spec.1.2

theorem trans_id : M.transition M (𝟙 U) = 𝟙 _ := by
  apply M.hom_ext
  · rw [trans_l,Category.comp_id,Category.id_comp]
  · rw [trans_x,res_id]

theorem trans_comp (f : U ⟶ V) (g : V ⟶ R) :
    M.transition P (f ≫ g) = M.transition N f ≫ N.transition P g := by
  apply P.hom_ext
  · rw [Category.assoc,trans_l,trans_l,← Category.assoc (M.transition N f),trans_l,Category.assoc]
  · rw [← res_comp,trans_x,trans_x,trans_x]

theorem trans_square (f : U ⟶ V) :
    IsPullback (M.transition N f) M.l N.l f := by
  apply IsPullback.mk' (M.trans_l N f)
  · intro T a b e e'
    apply M.hom_ext e'
    rw [← M.trans_x N f,res_comp,res_comp,e]
  intro T a b h
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := M.universal b (res _ a N.x) (by rw [natural,N.eq,onTest_res])
  refine ⟨g,N.hom_ext ?_ ?_,hg⟩
  · rw [Category.assoc,trans_l,← Category.assoc,hg,h]
  · rw [← res_comp,trans_x,hg']

end LiftModel

abbrev smaller {O W : X.Opens} (e : O ≤ W) : openTest O ⟶ openTest W :=
  MorphismProperty.Over.homMk (X.homOfLE e) (X.homOfLE_ι e)

def LocalModels (z : global (nextObj A)) : Prop :=
  ∀ t : X, ∃ O : X.Opens, t ∈ O ∧ Nonempty (LiftModel z (openTest O))

namespace LocalModels

variable (z : global (nextObj A)) (h : LocalModels z)

abbrev Index := {O : X.Opens // Nonempty (LiftModel z (openTest O))}
def model (i : Index z) : LiftModel z (openTest i.val) := i.property.some
def overlap (i j : Index z) : Index z :=
  ⟨i.val ⊓ j.val,⟨(model z i).restrict (smaller inf_le_left)⟩⟩

def atlas (h : LocalModels z) : X.OpenCover where
  I₀ := Index z
  X i := i.val.toScheme
  f i := i.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,fun i => inferInstanceAs (IsOpenImmersion i.val.ι)⟩
    intro x
    obtain ⟨O,hx,hO⟩ := h x
    exact ⟨⟨O,hO⟩,⟨x,hx⟩,rfl⟩

instance index_order : PartialOrder (atlas z h).I₀ := inferInstanceAs (PartialOrder (Index z))

instance directed : (atlas z h).LocallyDirected where
  trans {i j} e := X.homOfLE (show (i : Index z).val ≤ (j : Index z).val from leOfHom e)
  trans_id i := by
    rw [← cancel_mono (i : Index z).val.ι, X.homOfLE_ι]
    exact (Category.id_comp _).symm
  trans_comp {i j k} e f := by
    rw [← cancel_mono (k : Index z).val.ι,Category.assoc,X.homOfLE_ι,X.homOfLE_ι,X.homOfLE_ι]
  w {i j} e := X.homOfLE_ι _
  directed {i j} t := by
    change Index z at i j
    let k := overlap z i j
    let a := pullback.fst i.val.ι j.val.ι
    let b := pullback.snd i.val.ι j.val.ι
    have e : i.val.ι (a t) = j.val.ι (b t) :=
      congrArg (fun m => m t) (show a ≫ i.val.ι = b ≫ j.val.ι from pullback.condition)
    have hmem : i.val.ι (a t) ∈ k.val := ⟨(a t).2,by rw [e]; exact (b t).2⟩
    refine ⟨k,homOfLE (show k ≤ i from (inf_le_left : i.val ⊓ j.val ≤ i.val)),homOfLE (show k ≤ j from (inf_le_right : i.val ⊓ j.val ≤ j.val)),
      ⟨_,hmem⟩,?_⟩
    apply a.isOpenEmbedding.injective
    apply i.val.ι.isOpenEmbedding.injective
    dsimp only [a]
    erw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.lift_fst_assoc,
      X.homOfLE_ι]
    rfl

def arrow {i j : Index z} (e : i ≤ j) :=
  (model z i).transition (model z j) (smaller (show i.val ≤ j.val from e))

def diagram : Index z ⥤ Scheme.{0} where
  obj i := (model z i).T.left
  map e := (arrow z (leOfHom e)).left
  map_id i := by
    have H : arrow z (le_refl i) = 𝟙 _ := by
      rw [arrow,over_open (smaller (le_refl i.val)) (𝟙 _),LiftModel.trans_id]
    exact congrArg (fun m => m.left) H
  map_comp {i j k} e f := by
    have H : arrow z (leOfHom (e ≫ f)) = arrow z (leOfHom e) ≫ arrow z (leOfHom f) := by
      unfold arrow
      rw [← LiftModel.trans_comp]
      exact congrArg ((model z i).transition (model z k)) (over_open _ _)
    exact congrArg (fun m => m.left) H

def data (h : LocalModels z) : Scheme.Cover.RelativeGluingData (atlas z h) where
  functor := diagram z
  natTrans :=
    { app := fun i => (model z i).l.left
      naturality := fun i j e => congrArg (fun m => m.left)
        ((model z i).trans_l (model z j) (smaller (show (i : Index z).val ≤ (j : Index z).val from leOfHom e))) }
  equifibered := fun i j e => left_pullback
    ((model z i).trans_square (model z j) (smaller (show (i : Index z).val ≤ (j : Index z).val from leOfHom e)))

end LocalModels

end
end ConjectureE.SheafLift
