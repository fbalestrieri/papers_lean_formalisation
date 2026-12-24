import ConjectureE.SheafLift.KummerAction

/-! # Pullback and geometric splitting of degree-one Kummer representatives -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 320000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {T U : X.Etale} {V W : Y.Etale}
    (n : ℕ) (q : Y ⟶ X)
attribute [local instance] inverse_additive inverse_left

abbrev nextRoot (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ q) :=
  pull q (mapNext (etaleInverseImage q) (inverseImageRoots q n)) i hi

theorem nextRoot_proj (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ q)
    (x : Sec (mid (rootsOfUnity X n)) T) :
    nextRoot n q i hi (atTest (proj _) T x) = atTest (proj _) V ((rootsMap n q i hi).zero x) :=
  pull_map q _ _ _ _ (mapNext_comm _ (inverseImageRoots q n)) i hi x

theorem nextRoot_nat (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ q)
    (j : W.left ⟶ U.left) (hj : j ≫ U.hom = W.hom ≫ q)
    (a : T ⟶ U) (b : V ⟶ W) (e : i ≫ a.left = b.left ≫ j)
    (x : Sec (nextObj (rootsOfUnity X n)) U) :
    nextRoot n q i hi (res _ a x) = res _ b (nextRoot n q j hj x) :=
  pull_nat q _ i hi j hj a b e x

abbrev globalNext : global (nextObj (rootsOfUnity X n)) →+ global (nextObj (rootsOfUnity Y n)) :=
  nextRoot n q (V := Brauer.topTest Y) (T := Brauer.topTest X)
    q ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem section_next (z : global (nextObj (rootsOfUnity X n)))
    (y : Sec (mid (rootsOfUnity X n)) T) (hy : atTest (proj _) _ y = onTest z T)
    (a : Y ⟶ T.left) (ha : a ≫ T.hom = q) :
    ∃ b : global (mid (rootsOfUnity Y n)), atTest (proj _) _ b = globalNext n q z := by
  let V : Y.Etale := Brauer.topTest Y
  have he : a ≫ T.hom = V.hom ≫ q := ha.trans (Category.id_comp _).symm
  refine ⟨(rootsMap n q a he).zero y,?_⟩
  rw [← nextRoot_proj,hy]
  have hj : q ≫ (Brauer.topTest X).hom = V.hom ≫ q :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have H := nextRoot_nat n q a he q hj (toTop T) (𝟙 V) he z
  rw [res_id] at H
  exact H

theorem Cyclic.split_next {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {n : ℕ} (p : X ⟶ space k) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : FiniteOverExtensions p) (prime : Nat.Prime n) {ζ : k} (h : IsPrimitiveRoot ζ n)
    (s : Y ⟶ space Ω) (hs : q ≫ p = s ≫ fieldExtensionMap Ω)
    (z : global (nextObj (rootsOfUnity X n))) :
    ∃ b : global (mid (rootsOfUnity Y n)), atTest (proj _) _ b = globalNext n q z := by
  haveI : NeZero n := ⟨prime.ne_zero⟩
  obtain ⟨T,y,hy,a,ha⟩ := split_lifts p h fin prime z Ω
  exact section_next n q z y hy (pullback.lift _ _ hs ≫ a)
    (by rw [Category.assoc,ha]; exact pullback.lift_fst ..)

end
end ConjectureE.SheafLift
