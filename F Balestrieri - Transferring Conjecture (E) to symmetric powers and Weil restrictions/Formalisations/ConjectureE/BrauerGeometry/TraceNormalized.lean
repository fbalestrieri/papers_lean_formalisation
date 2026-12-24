import ConjectureE.BrauerGeometry.TraceDefect

/-! # Brauer vanishing for normalized Kummer classes on the ordered open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open Third RootTrace DivisionTheory.Division
variable {U : X.Etale} {n : ℕ}
local notation "G" => multiplicativeGroup

open Equiv
namespace Configuration
variable {V : Scheme.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : X ⟶ space k} {s : V ⟶ space k} (D : Symmetric.Ordered p s ι)

variable [IsReduced D.U] [IsSeparated s] [CharZero k] [Smooth p]
    [GeometricallyIntegral p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X]
    {q : Y ⟶ space k}

/-- Killing a class on the ordered open already on Kummer cohomology rules
out all line-bundle terms in the descent obstruction. Testing two-step arcs then
kills the remaining factor set with values in units. -/
theorem normalized {i j : ι} (hij : i ≠ j) (hq : Variety q)
    (o : V ⟶ Y) (ho : o ≫ q = s) (u : Brauer.Br Y)
    (hn : 0 < n) (w : H V n 2)
    (hb : kummerBrauer V n hn w = brauerPullback o u)
    (hw : rootsPullback D.q n 2 w = 0)
    (ht : ∀ a : Pic.H D.U, n • a = 0 → a = 0)
    (hu : Function.Bijective (constantUnit (site D) (D.q ≫ s))) :
    brauerPullback o u = 0 := by
  obtain ⟨z,rfl⟩ := represented w
  let f := kummerInclusion V n
  let a := z ≫ nextMap (nextMap f)
  have he : classOf.{0} a = (brauerPullback o u).val := by
    rw [← hb,kummerBrauer_val]
    have h := class_map.{0} (𝟭 (Ab V)) f z
    rw [mapExt_id] at h
    exact h.symm
  have h₀ : brauerPullback D.q (brauerPullback o u) = 0 := by
    rw [← hb,kummerBrauer_natural,hw,map_zero]
  have t := torsor D
  obtain ⟨c,hc⟩ := kummer_defect t.mul ht z hw
  choose b e using fun g h => hu.surjective (c g h)
  have hc' : HasDefect (G V) (turn D) (value a (site D))
      (fun g h => constantUnit (site D) (D.q ≫ s) (b g h)) := by
    simp_rw [e]
    exact hc
  have h := kill_symmetric hq u o (by rw [ho];rfl) hij t.id t.mul
    (fun g => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (D.action_q g)))
    (tests D hij) a he b hc' hu.injective h₀
  apply Subtype.ext
  change (brauerPullback o u).val = 0
  rw [← he,← cohom_value,cohom_vanish]
  apply t.lift
  rw [res_value]
  exact h

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
