import ConjectureE.BrauerGeometry.TraceSymmetry
import ConjectureE.Weil.OrbitTransfer
import ConjectureE.SheafLift.InvariantLift

/-! # Lifting an unordered class to an arithmetic factor after enlarging coefficients -/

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

open ProjectiveSpace
open TopologicalSpace
variable {V : Scheme.{0}} {p : X ⟶ space k} {s : V ⟶ space k} {m d n : ℕ}

open RootTrace
namespace Configuration
open Symmetric.Ordered.Change
variable [Nonempty (Fin m)] (D : Symmetric.Ordered p s (Fin m))

theorem components_fixed
    (hi : Function.Injective (fun a : Fin m → GeometricH2 p n =>
      ∑ i, rootsPullback (member D i) n 2 (a i)))
    (a : Fin m → GeometricH2 p n) (x : H D.U n 2)
    (ha : ∑ i, rootsPullback (member D i) n 2 (a i) =
      geomRestriction (D.j ≫ D.b) n x) (i : Fin m) : a i ∈ invariantH2 p n := by
  intro σ
  have he : (fun i => rootsPullback (scalarAutomorphism p σ) n 2 (a i)) = a := by
    apply hi
    dsimp only
    rw [ha]
    refine Eq.trans ?_ (rootsGaloisAction_fixes_restriction (D.j ≫ D.b) n 2 σ x)
    change _ = rootsPullback (scalarAutomorphism (D.j ≫ D.b) σ) n 2
      (geomRestriction (D.j ≫ D.b) n x)
    rw [← ha,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [twice,twice,member_galois]
  exact congrFun he i

variable [NumberField k] [IsSeparated s] [IsReduced D.U] [SmoothOfRelativeDimension d p]
    (hp : Variety p) (hd : 2 ≤ d) (hz : FirstZeros p)
include hp hd hz

theorem invariant (hn : 0 < n) (x : H V n 2) :
    ∃ a : invariantH2 p n, geomRestriction (D.j ≫ D.b) n (rootsPullback D.q n 2 x) =
      ∑ i, rootsPullback (member D i) n 2 a.val := by
  have hi := (first_second D hp hd hz).2 n hn
  obtain ⟨a,ha⟩ := hi.2 (geomRestriction (D.j ≫ D.b) n (rootsPullback D.q n 2 x))
  let t := Classical.arbitrary (Fin m)
  refine ⟨⟨a t,components_fixed D hi.1 a _ ha t⟩,ha.symm.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  have he := congrFun (equal_components D hi.1 a x ha (Equiv.swap t i)) i
  simpa using congrArg (rootsPullback (member D i) n 2) he

open Third

theorem arithmetic_factor (hn : 0 < n) (x : H V n 2) :
    ∃ (l : ℕ), 0 < l ∧ ∃ (e : n ∣ l) (w : H X l 2),
      geomRestriction (D.j ≫ D.b) l (rootsPullback D.q l 2 (increase e x)) =
        geomRestriction (D.j ≫ D.b) l (∑ i, rootsPullback (D.j ≫ D.π i) l 2 w) := by
  haveI := hp.smooth
  haveI := hp.proper p
  haveI := hp.geometricallyIntegral
  obtain ⟨a,ha⟩ := invariant D hp hd hz hn x
  obtain ⟨l,hl,e,w,hw⟩ := Third.invariant_lift p hn (hz n hn) a
  refine ⟨l,hl,e,w,?_⟩
  rw [increase_pull,increase_pull,ha,Weil.increase_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← increase_pull,← hw]
  change rootsPullback (member D i) l 2 (rootsPullback (geometricProjection p) l 2 w) =
    rootsPullback (geometricProjection (D.j ≫ D.b)) l 2 (rootsPullback (D.j ≫ D.π i) l 2 w)
  rw [twice,twice,member_projection]

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
