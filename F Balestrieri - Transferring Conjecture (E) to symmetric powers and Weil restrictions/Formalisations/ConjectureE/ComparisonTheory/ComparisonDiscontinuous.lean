import ConjectureE.ComparisonTheory.ComparisonPoint
import ConjectureE.ComparisonTheory.ComparisonProduct

/-! # Sheaves of all discontinuous sections indexed by geometric points -/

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

variable {ι : Type} (π : ι → (pt ⟶ X)) {A B C : ι → AddCommGrpCat.{0}}

abbrev Arrows (U : X.Etale) (i : ι) := top ⟶ (etaleBaseChange (π i)).obj U

abbrev all (A : ι → AddCommGrpCat.{0}) :=
  product (fun i => (etaleDirectImage (π i)).obj (pointSheaf (A i)))

def allMap (a : ∀ i, A i ⟶ B i) : all π A ⟶ all π B where
  hom :=
    { app := fun _ => AddCommGrpCat.ofHom
        { toFun := fun s i y => a i (s i y)
          map_zero' := funext fun i => funext fun _ => map_zero (a i).hom
          map_add' s t := funext fun i => funext fun y => map_add (a i).hom (s i y) (t i y) }
      naturality := fun _ _ _ => rfl }

theorem all_inj {a : ∀ i, A i ⟶ B i} (ha : ∀ i, Function.Injective (a i)) (U : X.Etale) :
    Function.Injective (atTest (allMap π a) U) :=
  fun _ _ he => funext fun i => funext fun x => ha i (congrFun (congrFun he i) x)

theorem all_surj {a : ∀ i, A i ⟶ B i} (ha : ∀ i, Function.Surjective (a i)) (U : X.Etale) :
    Function.Surjective (atTest (allMap π a) U) := by
  intro t
  choose v hv using fun i x => ha i (t i x)
  exact ⟨v,funext fun i => funext (hv i)⟩

theorem all_exact {a : ∀ i, A i ⟶ B i} {b : ∀ i, B i ⟶ C i}
    (h : ∀ i s, b i s = 0 → ∃ t, a i t = s)
    (U : X.Etale) (s : Sec (all π B) U) (hs : atTest (allMap π b) U s = 0) :
    ∃ t, atTest (allMap π a) U t = s := by
  choose v hv using fun i x => h i (s i x) (congrFun (congrFun hs i) x)
  exact ⟨v,funext fun i => funext (hv i)⟩

theorem all_zero {a : ∀ i, A i ⟶ B i} {b : ∀ i, B i ⟶ C i}
    (h : ∀ i, a i ≫ b i = 0) : allMap π a ≫ allMap π b = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro s
  exact funext fun i => funext fun x => ConcreteCategory.congr_hom (h i) (s i x)

theorem all_injective (h : ∀ i, Injective (A i)) : Injective (all π A) :=
  product_injective _ fun i => direct_injective (π i)

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
