import ConjectureE.GeometricCohomology.DeRham.Cone

/-! # Exactness of the comparison mapping cone -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

namespace Comparison

variable {P Q : Resolution X} (f : Comparison P Q)

theorem lift_pair (n : ℕ) (x : X) (a : P.term (n+1)) (b : Q.term n)
    (ha : P.d (n+1) a ∈ (P.term (n+2)).van x)
    (hb : At x (f.map (n+1) a) (Q.d n b)) :
    ∃ c : P.term n, At x a (P.d n c) ∧ Q.d n (f.map n c - b) ∈ (Q.term (n+1)).van x := by
  obtain ⟨c,hc⟩ := P.lift n x a ha
  refine ⟨c,hc,?_⟩
  rw [map_sub]
  exact ((f.comm n c x).symm.trans ((f.pres (n+1)).at_eq hc.symm)).trans hb

theorem cone_lift (n : ℕ) (x : X) (u : coneTerm P Q (n+1))
    (h : f.coneD (n+1) u ∈ (coneTerm P Q (n+2)).van x) :
    ∃ v, At x u (f.coneD n v) := by
  change P.term (n+1) × Q.term n at u
  rcases u with ⟨a,b⟩
  obtain ⟨c,hc,he⟩ := f.lift_pair n x a b h.1 h.2
  cases n with
  | zero =>
    obtain ⟨s,hs⟩ := Q.initial x _ he
    have hu := hs.trans (f.aug s x).symm
    refine ⟨c - P.unit s,?_,?_⟩
    · change At x a (P.d 0 (c - P.unit s))
      rw [map_sub,P.unit_closed,sub_zero]
      exact hc
    · change At x b (f.map 0 (c - P.unit s))
      apply At.symm
      rw [At,map_sub,sub_right_comm]
      exact hu
  | succ n =>
    obtain ⟨s,hs⟩ := Q.lift n x _ he
    refine ⟨(c,s),hc,?_⟩
    change At x b (f.map (n+1) c - Q.d n s)
    apply At.symm
    rw [At,sub_right_comm]
    exact hs

def cone : Exact X where
  term := coneTerm P Q
  d := f.coneD
  fine n := by
    cases n with
    | zero => exact P.fine 0
    | succ n => exact (P.fine (n+1)).prod (Q.fine n)
  pres := f.cone_pres
  sq := f.cone_square
  initial := f.cone_initial
  lift := f.cone_lift

end Comparison
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
