import ConjectureE.GeometricCohomology.Jets.KummerValues

/-! # Skyscraper sheaves over the complex point -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

abbrev pt := Spec CField
abbrev top := Brauer.topTest pt

theorem point_in_cover {U : pt.Etale} {R : Sieve U} (h : R ∈ pt.smallEtaleTopology U)
    (x : top ⟶ U) : R x := by
  obtain ⟨V,i,t,hi,-,-⟩ :=
    (etaleSieve_cover_iff _ _).mp (pt.smallEtaleTopology.pullback_stable x h)
      (IsLocalRing.closedPoint ℂ)
  obtain ⟨s⟩ := Brauer.test_section ℂ V t
  have he : s ≫ i = 𝟙 top := (Brauer.terminalTest pt).hom_ext _ _
  have hx := R.downward_closed (f := i ≫ x) hi s
  rwa [← Category.assoc,he,Category.id_comp] at hx

variable (A : AddCommGrpCat.{0})

def pointPresheaf : pt.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj V := AddCommGrpCat.of ((top ⟶ V.unop) → A)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s x => s (x ≫ i.unop)
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := by
    ext s x
    exact congrArg s (Category.comp_id x)
  map_comp i j := by
    ext s x
    exact congrArg s (Category.assoc x j.unop i.unop).symm

theorem point_sheaf : Presheaf.IsSheaf pt.smallEtaleTopology (pointPresheaf A) := by
  intro E U R h s hs
  let val (x : top ⟶ U) : E ⟶ (pointPresheaf A).obj (op top) := s x (point_in_cover h x)
  let t : E ⟶ (pointPresheaf A).obj (op U) := AddCommGrpCat.ofHom
    { toFun := fun b x => val x b (𝟙 top)
      map_zero' := funext fun x => congrFun (map_zero (val x).hom) _
      map_add' b c := funext fun x => congrFun (map_add (val x).hom b c) _ }
  refine ⟨t,?_,?_⟩
  · intro V i hi
    apply AddCommGrpCat.ext
    intro b
    funext x
    have e : s i hi ≫ (pointPresheaf A).map x.op = val (x ≫ i) :=
      (hs.to_sieveCompatible i x hi).symm
    have eq := congrFun (ConcreteCategory.congr_hom e b) (𝟙 top)
    change (show E ⟶ (pointPresheaf A).obj (op V) from s i hi) b (𝟙 top ≫ x) = val (x ≫ i) b (𝟙 top) at eq
    rw [Category.id_comp] at eq
    exact eq.symm
  · intro z hz
    apply AddCommGrpCat.ext
    intro b
    funext x
    have e : z ≫ (pointPresheaf A).map x.op = val x := hz x (point_in_cover h x)
    have eq := congrFun (ConcreteCategory.congr_hom e b) (𝟙 top)
    change (show E ⟶ (pointPresheaf A).obj (op U) from z) b (𝟙 top ≫ x) = val x b (𝟙 top) at eq
    rw [Category.id_comp] at eq
    exact eq

def pointSheaf : Ab pt := ⟨pointPresheaf A,point_sheaf A⟩

variable {A} {F G : Ab pt}

def evalTop (f : F ⟶ pointSheaf A) : F.obj.obj (op top) ⟶ A := AddCommGrpCat.ofHom
  { toFun := fun u => atTest f top u (𝟙 top)
    map_zero' := congrFun (map_zero (atTest f top)) _
    map_add' u v := congrFun (map_add (atTest f top) u v) _ }

def fromTop (b : F.obj.obj (op top) ⟶ A) : F ⟶ pointSheaf A where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom
        { toFun := fun u x => b (res F x u)
          map_zero' := funext fun x => by rw [map_zero,map_zero]; rfl
          map_add' u v := funext fun x => by rw [map_add,map_add]; rfl }
      naturality := by
        intro V W i
        apply AddCommGrpCat.ext
        intro u
        funext x
        exact congrArg b (res_comp F x i.unop u) }

theorem evalTop_ext {f g : F ⟶ pointSheaf A} (h : evalTop f = evalTop g) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro u
  funext x
  have he := ConcreteCategory.congr_hom h (res F x u)
  change atTest f top (res F x u) (𝟙 top) = atTest g top (res F x u) (𝟙 top) at he
  rw [natural,natural] at he
  change atTest f V.unop u (𝟙 top ≫ x) = atTest g V.unop u (𝟙 top ≫ x) at he
  rw [Category.id_comp] at he
  exact he

theorem point_injective [Injective A] : Injective (pointSheaf A) := by
  constructor
  intro F G f i hi
  let j := i.hom.app (op top)
  haveI : Mono j := (AddCommGrpCat.mono_iff_injective _).mpr (atTest_injective i top)
  let t := Injective.factorThru (evalTop f) j
  refine ⟨fromTop t,evalTop_ext ?_⟩
  apply AddCommGrpCat.ext
  intro u
  change t (res G (𝟙 top) (j u)) = evalTop f u
  rw [res_id]
  exact ConcreteCategory.congr_hom (Injective.comp_factorThru (evalTop f) j) u

theorem direct_injective (x : pt ⟶ X) [Injective A] :
    Injective ((etaleDirectImage x).obj (pointSheaf A)) :=
  (etaleAdj x).map_injective _ point_injective

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
