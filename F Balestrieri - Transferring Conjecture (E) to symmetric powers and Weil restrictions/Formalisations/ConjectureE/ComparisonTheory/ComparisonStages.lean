import ConjectureE.ComparisonTheory.GodementLocal
import ConjectureE.ComparisonTheory.ComparisonLocal

/-! # The analytic Godement terms on varying étale tests -/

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
open ConjectureEGeometry.ZeroCycles

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

abbrev coeff (p : X ⟶ Spec CField) (K : Type) [AddCommGroup K] :=
  System.constant (Pt p) K

abbrev layer (p : X ⟶ Spec CField) (K : Type) [AddCommGroup K] (k : ℕ) :=
  (coeff p K).iter k

def stageAlong (i : Y ⟶ X) (hi : i ≫ p = q) (a : K →+ L) (k : ℕ) :
    System.Hom (layer p K k) (layer q L k) (overMap i hi) :=
  (System.constantMap (overMap_continuous i hi) a).iter (overMap_continuous i hi) k

theorem stageAlong_identity (p : X ⟶ Spec CField) (K : Type) [AddCommGroup K] (k : ℕ)
    (s : (layer p K k).Raw) :
    (stageAlong (𝟙 X) (Category.id_comp p) (AddMonoidHom.id K) k).raw s = s := by
  have he : overMap (𝟙 X) (Category.id_comp p) = id :=
    funext fun _ => Subtype.ext (Category.comp_id _)
  unfold stageAlong
  generalize_proofs h
  rw [he] at *
  exact congrArg (fun m => m.raw s) (System.Hom.iter_identity (coeff p K) k)

variable {rS : S ⟶ Spec CField}

theorem stageAlong_comp (i : Y ⟶ X) (hi : i ≫ p = q)
    (j : S ⟶ Y) (hj : j ≫ q = rS)
    (l : S ⟶ X) (hl : l ≫ p = rS) (he : j ≫ i = l)
    (a : K →+ L) (b : L →+ M) (k : ℕ) (s : (layer p K k).Raw) :
    (stageAlong j hj b k).raw ((stageAlong i hi a k).raw s) =
      (stageAlong l hl (b.comp a) k).raw s := by
  have e : overMap i hi ∘ overMap j hj = overMap l hl := by
    funext x
    exact Subtype.ext ((Category.assoc ..).trans (congrArg (morphism x ≫ ·) he))
  let F := System.constantMap (overMap_continuous i hi) a
  let G := System.constantMap (overMap_continuous j hj) b
  refine Eq.trans (congrArg (fun m => m.raw s)
    (F.iter_then G (overMap_continuous i hi) (overMap_continuous j hj) k)).symm ?_
  have step {u v : Pt rS → Pt p} (hu : Continuous u) (hv : Continuous v) (h : u = v) :
      ((System.constantMap hu (b.comp a)).iter hu k).raw s =
        ((System.constantMap hv (b.comp a)).iter hv k).raw s := by subst v; rfl
  exact step ((overMap_continuous i hi).comp (overMap_continuous j hj))
    (overMap_continuous l hl) e

variable (p : X ⟶ Spec CField) (K : Type) [AddCommGroup K]

theorem test_over (i : V ⟶ U) : i.left ≫ U.hom ≫ p = V.hom ≫ p := by
  rw [← Category.assoc,MorphismProperty.Over.w]

def testRes (i : V ⟶ U) (k : ℕ) :=
  stageAlong i.left (test_over p i) (AddMonoidHom.id K) k

def stagePre (k : ℕ) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj V := AddCommGrpCat.of (layer (V.unop.hom ≫ p) K k).Raw
  map i := AddCommGrpCat.ofHom (testRes p K i.unop k).raw
  map_id _ := AddCommGrpCat.ext fun s => stageAlong_identity _ _ _ s
  map_comp i j := AddCommGrpCat.ext fun s =>
    (stageAlong_comp i.unop.left (test_over p i.unop) j.unop.left (test_over p j.unop)
      _ (test_over p (j.unop ≫ i.unop)) rfl (AddMonoidHom.id K) (AddMonoidHom.id K) k s).symm

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
