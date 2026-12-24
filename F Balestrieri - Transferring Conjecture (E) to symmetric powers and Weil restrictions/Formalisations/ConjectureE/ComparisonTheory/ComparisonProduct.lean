import ConjectureE.SheafLift.EtaleResolution

/-! # Pointwise products of abelian étale sheaves -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry.EtaleBrauer
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}}
    {U V W : X.Etale} {n m k r : ℕ}

variable {ι : Type} (A : ι → Ab X)

def productPre : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj V := AddCommGrpCat.of (∀ i, (A i).obj.obj V)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s i => (A i).obj.map f (s i)
      map_zero' := funext fun i => map_zero ((A i).obj.map f).hom
      map_add' s t := funext fun i => map_add ((A i).obj.map f).hom (s i) (t i) }
  map_id V := by
    ext s i
    exact ConcreteCategory.congr_hom ((A i).obj.map_id V) (s i)
  map_comp f g := by
    ext s i
    exact ConcreteCategory.congr_hom ((A i).obj.map_comp f g) (s i)

def projectionPre (i : ι) : productPre A ⟶ (A i).obj where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun s => s i
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality _ _ _ := rfl

def diagonalPre {F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}}
    (f : ∀ i, F ⟶ (A i).obj) : F ⟶ productPre A where
  app V := AddCommGrpCat.ofHom
    { toFun := fun s i => (f i).app V s
      map_zero' := funext fun i => map_zero ((f i).app V).hom
      map_add' s t := funext fun i => map_add ((f i).app V).hom s t }
  naturality V W g := by
    apply AddCommGrpCat.ext
    intro s
    funext i
    exact NatTrans.naturality_apply (f i) g s

def productCone :
    Cone (Discrete.functor A ⋙ sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0}) where
  pt := productPre A
  π := Discrete.natTrans (fun i => projectionPre A i.as)

def productLimit : IsLimit (productCone A) where
  lift S := diagonalPre A (fun i => S.π.app ⟨i⟩)
  fac _ _ := rfl
  uniq S m hm := by
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.ext
    intro s
    funext i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm ⟨i⟩) V) s

def product : Ab X := ⟨productPre A,Sheaf.isSheaf_of_isLimit _ _ (productLimit A)⟩

def productProjection (i : ι) : product A ⟶ A i := ⟨projectionPre A i⟩

def diagonal {F : Ab X} (f : ∀ i, F ⟶ A i) : F ⟶ product A :=
  ⟨diagonalPre A (fun i => (f i).hom)⟩

theorem product_ext {F : Ab X} {f g : F ⟶ product A}
    (h : ∀ i, f ≫ productProjection A i = g ≫ productProjection A i) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro s
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) (h i)) V) s

theorem product_injective (h : ∀ i, Injective (A i)) : Injective (product A) := by
  constructor
  intro F G f i hi
  refine ⟨diagonal A (fun j => Injective.factorThru (f ≫ productProjection A j) i),product_ext A ?_⟩
  intro j
  exact Injective.comp_factorThru (f ≫ productProjection A j) i

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
