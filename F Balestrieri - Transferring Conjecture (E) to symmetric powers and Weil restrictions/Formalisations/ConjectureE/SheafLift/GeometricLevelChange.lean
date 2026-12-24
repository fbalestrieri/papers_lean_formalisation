import ConjectureE.SheafLift.LargerCoefficients

/-! # Change of level and restriction to the geometric fibre -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

variable {X Y : Scheme.{0}} {A B : Ab X} {U T : X.Etale} {V : Y.Etale}
    {n m d : ℕ}

theorem compare_change (p : Y ⟶ X) (h : n ∣ m) (x : Sec (two (rootsOfUnity X n)) T) :
    Lifts (rootsOfUnity Y m)
      ((usual m p T).second ((changeCoeff (larger X h) T).second x) -
        (changeCoeff (larger Y h) (changed p T)).second ((usual n p T).second x)) := by
  refine compare_natural p (fun U => (usual m p U).comp (changeCoeff (larger X h) U))
    (fun U => (changeCoeff (larger Y h) _).comp (usual n p U))
    (fun a => (change_square_same _ a).comp (usual_square m p a))
    (fun a => (usual_square n p a).comp (change_square_same _ _)) ?_ T x
  intro V z
  change (usual m p V).coeff (atTest (larger X h) _ z) =
    atTest (larger Y h) _ ((usual n p V).coeff z)
  apply atTest_injective (kummerInclusion Y m) _
  rw [larger_at,usual,usual,root_units,root_units,larger_at]

theorem change_restrict (p : Y ⟶ X) (h : n ∣ m)
    (i : V.left ⟶ T.left) (e : i ≫ T.hom = V.hom ≫ p)
    (x : Sec (two (rootsOfUnity X n)) T) :
    Lifts (rootsOfUnity Y m)
      ((rootsMap m p i e).second ((changeCoeff (larger X h) T).second x) -
        (changeCoeff (larger Y h) V).second ((rootsMap n p i e).second x)) := by
  rw [root_restrict m p i e,root_restrict n p i e,(change_square_same _ _).second,← map_sub]
  exact (compare_change p h x).restrict _

theorem geometric_change (p : Y ⟶ X) (h : n ∣ m) (i : Y ⟶ T.left) (e : i ≫ T.hom = p)
    (x : Sec (two (rootsOfUnity X n)) T) :
    geometricClass m p i e ((changeCoeff (larger X h) T).second x) =
      increase h (geometricClass n p i e x) := by
  unfold geometricClass increase
  rw [← change_cohom]
  apply cohom_eq.mpr
  exact change_restrict (V := Brauer.topTest Y) (T := T) p h i (e.trans (Category.id_comp _).symm) x

theorem level_change {k : Type} [Field k] (p : X ⟶ space k) (h : n ∣ m) (E : Level k)
    (x : atLevel p (two (rootsOfUnity X n)) E) :
    geoClass p m E ((changeCoeff (larger X h) _).second x) =
      increase h (geoClass p n E x) := geometric_change _ _ _ _ _

end
end ConjectureE.SheafLift.Third
