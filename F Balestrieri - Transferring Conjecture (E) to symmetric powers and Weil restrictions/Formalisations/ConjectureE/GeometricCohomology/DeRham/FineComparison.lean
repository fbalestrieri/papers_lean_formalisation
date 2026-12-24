import ConjectureE.GeometricCohomology.DeRham.ConeExact

/-! # The comparison map is an isomorphism modulo locally zero cochains -/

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

def Resolution.Boundary (P : Resolution X) : (n : ℕ) → P.term n → Prop
  | 0, u => Zero u
  | n+1, u => ∃ v, Zero (u - P.d n v)

namespace Comparison

variable {P Q : Resolution X} (f : Comparison P Q)

theorem cycles_injective (n : ℕ) (a : P.term n) (ha : Zero (P.d n a))
    (h : Q.Boundary n (f.map n a)) : P.Boundary n a := by
  cases n with
  | zero =>
    exact fun x => f.cone_initial x a ⟨ha x,h x⟩
  | succ n =>
    obtain ⟨b,hb⟩ := h
    obtain ⟨v,hv⟩ := f.cone.exact_global n (a,b) (fun x => ⟨ha x,hb x⟩)
    cases n with
    | zero => exact ⟨v,fun x => (hv x).1⟩
    | succ n =>
      change P.term (n+1) × Q.term n at v
      exact ⟨v.1,fun x => (hv x).1⟩

end Comparison
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
