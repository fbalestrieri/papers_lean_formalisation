import ConjectureE.GeometricCohomology.DeRham.FineExact

/-! # The mapping cone of two fine resolutions of the constants -/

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

structure Resolution (X : TopCat.{0}) where
  term : ℕ → Term X
  d : (n : ℕ) → term n →ₗ[ℝ] term (n+1)
  unit : ℝ →ₗ[ℝ] term 0
  fine : ∀ n, Fine (term n)
  pres : ∀ n, LocalMap (d n)
  sq : ∀ n u, d (n+1) (d n u) = 0
  unit_closed : ∀ c, d 0 (unit c) = 0
  mono : ∀ x c, unit c ∈ (term 0).van x → c = 0
  initial : ∀ x u, d 0 u ∈ (term 1).van x → ∃ c, At x u (unit c)
  lift : ∀ n x u, d (n+1) u ∈ (term (n+2)).van x → ∃ v, At x u (d n v)

structure Comparison (P Q : Resolution X) where
  map : (n : ℕ) → P.term n →ₗ[ℝ] Q.term n
  pres : ∀ n, LocalMap (map n)
  aug : ∀ c x, At x (map 0 (P.unit c)) (Q.unit c)
  comm : ∀ n u x, At x (map (n+1) (P.d n u)) (Q.d n (map n u))

namespace Comparison

variable {P Q : Resolution X} (f : Comparison P Q)

def coneTerm (P Q : Resolution X) : ℕ → Term X
  | 0 => P.term 0
  | n+1 => (P.term (n+1)).prod (Q.term n)

def coneD : (n : ℕ) → coneTerm P Q n →ₗ[ℝ] coneTerm P Q (n+1)
  | 0 => (P.d 0).prod (f.map 0)
  | n+1 =>
    let p := LinearMap.fst ℝ (P.term (n+1)) (Q.term n)
    let q := LinearMap.snd ℝ (P.term (n+1)) (Q.term n)
    ((P.d (n+1)).comp p).prod ((f.map (n+1)).comp p - (Q.d n).comp q)

theorem cone_pres (n : ℕ) : LocalMap (f.coneD n) := by
  cases n with
  | zero =>
    intro x u hu
    exact ⟨P.pres 0 x u hu,f.pres 0 x u hu⟩
  | succ n =>
    intro x u hu
    exact ⟨P.pres _ x _ hu.1,((Q.term _).van x).sub_mem
      (f.pres _ x _ hu.1) (Q.pres _ x _ hu.2)⟩

theorem cone_square (n : ℕ) (u : coneTerm P Q n) : Zero (f.coneD (n+1) (f.coneD n u)) := by
  intro x
  cases n with
  | zero =>
    change P.d 1 (P.d 0 u) ∈ (P.term 2).van x ∧ _
    rw [P.sq]
    exact ⟨((P.term _).van x).zero_mem,f.comm 0 u x⟩
  | succ n =>
    rcases (show P.term (n+1) × Q.term n from u) with ⟨a,b⟩
    change P.d (n+2) (P.d (n+1) a) ∈ (P.term (n+3)).van x ∧
      f.map (n+2) (P.d (n+1) a) - Q.d (n+1) (f.map (n+1) a - Q.d n b) ∈
        (Q.term (n+2)).van x
    rw [P.sq,map_sub,Q.sq,sub_zero]
    exact ⟨((P.term _).van x).zero_mem,f.comm _ _ x⟩

theorem cone_initial (x : X) (u : P.term 0) (h : f.coneD 0 u ∈ (coneTerm P Q 1).van x) :
    u ∈ (P.term 0).van x := by
  obtain ⟨c,hc⟩ := P.initial x u h.1
  have he := ((f.pres 0).at_eq hc).trans (f.aug c x)
  have hz := Q.mono x c (he.symm.zero h.2)
  rw [hz,map_zero] at hc
  exact hc.zero ((P.term 0).van x).zero_mem

end Comparison
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
