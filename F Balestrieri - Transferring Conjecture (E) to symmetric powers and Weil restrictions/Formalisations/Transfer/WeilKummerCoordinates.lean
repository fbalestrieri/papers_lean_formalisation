import Transfer.WeilKummerAxis

/-! # Restriction to one geometric coordinate

A map into a product which is constant on every other coordinate
recovers precisely the selected component of a second Kummer class.
We also use this when the geometric factors are conjugate varieties.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [IsAlgClosed F] {I : Type} [Fintype I] {X : I → Scheme.{0}}
    {T U : Scheme.{0}} {n : ℕ}

theorem constant_zero (r : T ⟶ space F) (s : space F ⟶ U) (x : H U n 2) :
    rootsPullback (r ≫ s) n 2 x = 0 := by
  have he : rootsPullback s n 2 x = 0 :=
    (Brauer.higher_cohomology_zero F (KummerSequence.rootsOfUnity (space F) n) 1).elim _ _
  rw [← pull_comp,he,map_zero]

variable (π : ∀ i, U ⟶ X i) (i : I) (r : T ⟶ space F)

def OffAxis (f : T ⟶ U) : Prop :=
  ∀ j, j ≠ i → ∃ z : space F ⟶ X j, f ≫ π j = r ≫ z

theorem axis_sum (f : T ⟶ U) (hf : OffAxis π i r f) (x : ∀ j, H (X j) n 2) :
    rootsPullback f n 2 (∑ j, rootsPullback (π j) n 2 (x j)) =
      rootsPullback (f ≫ π i) n 2 (x i) := by
  rw [map_sum,Finset.sum_eq_single i]
  · exact pull_comp _ _ _
  · intro j _ hj
    obtain ⟨z,hz⟩ := hf j hj
    rw [pull_comp,hz,constant_zero]
  · simp

theorem axes_agree (f g : T ⟶ U) (hf : OffAxis π i r f) (hg : OffAxis π i r g)
    (hi : f ≫ π i = g ≫ π i)
    (surj : Function.Surjective (fun x : ∀ j, H (X j) n 2 =>
      ∑ j, rootsPullback (π j) n 2 (x j))) (z : H U n 2) :
    rootsPullback f n 2 z = rootsPullback g n 2 z := by
  obtain ⟨x,rfl⟩ := surj z
  exact (axis_sum π i r f hf x).trans
    ((congrArg (fun a => rootsPullback a n 2 (x i)) hi).trans (axis_sum π i r g hg x).symm)

end
end ConjectureE.Transfer.Weil.Kummer
