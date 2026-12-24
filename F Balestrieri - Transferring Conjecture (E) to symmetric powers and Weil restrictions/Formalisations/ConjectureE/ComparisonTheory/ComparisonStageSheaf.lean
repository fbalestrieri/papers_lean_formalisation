import ConjectureE.ComparisonTheory.ComparisonPairs

/-! # Étale acyclicity of every analytic Godement term -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000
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

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

abbrev localMap (U : X.Etale) (K : Type) [AddCommGroup K] (k : ℕ) :=
  stageAlong (p := p) U.hom rfl (AddMonoidHom.id K) k

def unroll (U : X.Etale) (K : Type) [AddCommGroup K] (k : ℕ) :
    Sec (discontinuous p K k) U →+ (layer (U.hom ≫ p) K k).Raw where
  toFun s y := (localMap p U K k).app y (applyPair p s (pair p y))
  map_zero' := funext fun y => map_zero ((localMap p U K k).app y)
  map_add' s t := funext fun y => map_add ((localMap p U K k).app y)
    (applyPair p s (pair p y)) (applyPair p t (pair p y))

theorem unroll_nat (i : V ⟶ U) (s : Sec (discontinuous p K k) U) :
    unroll p V K k (res _ i s) = (testRes p K i k).raw (unroll p U K k s) := by
  funext y
  let z := overMap i.left (test_over p i) y
  obtain ⟨t,-,ht⟩ := (layer p K k).through (pair p z).1 (applyPair p s (pair p z))
  have he : t (pair p y).1 = applyPair p (res _ i s) (pair p y) := by
    dsimp only [z] at ht
    rw [pair_natural] at ht
    exact ht
  have hw : (testRes p K i k).raw ((localMap p U K k).raw t) =
      (localMap p V K k).raw t :=
    stageAlong_comp U.hom rfl i.left (test_over p i) V.hom rfl (MorphismProperty.Over.w i)
      (AddMonoidHom.id K) (AddMonoidHom.id K) k t
  change (localMap p V K k).app y (applyPair p (res _ i s) (pair p y)) =
    (testRes p K i k).app y ((localMap p U K k).app z (applyPair p s (pair p z)))
  rw [← ht,← he]
  exact congrFun hw.symm y

theorem unroll_bijective [Smooth p] (U : X.Etale) (K : Type) [AddCommGroup K] (k : ℕ) :
    Function.Bijective (unroll p U K k) := by
  haveI := U.prop
  have h (y : Pt (U.hom ≫ p)) : Function.Bijective ((localMap p U K k).app y) :=
    System.constant_local (K := K) (etale_local U.hom p) k y
  constructor
  · intro s t e
    exact (apply_bijective p U K k).injective (funext fun y => (h y).injective (congrFun e y))
  · intro t
    choose v hv using fun y => (h y).surjective (t y)
    obtain ⟨s,rfl⟩ := (apply_bijective p U K k).surjective v
    exact ⟨s,funext hv⟩

variable [Smooth p] (K : Type) [AddCommGroup K] (k : ℕ)

def unrollNat : (discontinuous p K k).obj ⟶ stagePre p K k where
  app V := AddCommGrpCat.ofHom (unroll p V.unop K k)
  naturality _ _ i := AddCommGrpCat.ext (unroll_nat p i.unop)

instance unroll_iso : IsIso (unrollNat p K k) := by
  haveI : ∀ V, IsIso ((unrollNat p K k).app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (unroll_bijective p V.unop K k)
  exact NatIso.isIso_of_isIso_app _

def stage : Ab X :=
  ⟨stagePre p K k,(Presheaf.isSheaf_of_iso_iff (asIso (unrollNat p K k))).mp
    (discontinuous p K k).property⟩

def stageIso : discontinuous p K k ≅ stage p K k :=
  { hom := ⟨unrollNat p K k⟩
    inv := ⟨inv (unrollNat p K k)⟩
    hom_inv_id := Sheaf.hom_ext (IsIso.hom_inv_id _)
    inv_hom_id := Sheaf.hom_ext (IsIso.inv_hom_id _) }

theorem stage_acyclic (r : ℕ) (u : Sheaf.H.{0} (stage p K k) (r+1)) : u = 0 := by
  let e := stageIso p K k
  have hz := acyclic (family p) (groups p K k) r (extPost u e.inv)
  calc
    u = extPost (extPost u e.inv) e.hom := by rw [post_post,e.inv_hom_id,extPost,Ext.comp_mk₀_id]
    _ = 0 := by rw [hz,extPost,Ext.zero_comp]

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
