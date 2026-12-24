import ConjectureE.GeometricCohomology.DeRham.FineComparison
import ConjectureE.GeometricCohomology.DeRham.Extend

/-! # Comparing fine resolutions by local extension -/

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

variable {P Q : Resolution X}

def Good (P Q : Resolution X) (n : ℕ) (g : P.term n →ₗ[ℝ] Q.term n) :=
  LocalMap g ∧ ∀ x u, P.d n u ∈ (P.term (n+1)).van x → Q.d n (g u) ∈ (Q.term (n+1)).van x

abbrev Candidate (P Q : Resolution X) (n : ℕ) :=
  {g : P.term n →ₗ[ℝ] Q.term n // Good P Q n g}

theorem first (h : Interpolates (Q.term 0)) (P : Resolution X) :
    ∃ g : Candidate P Q 0, ∀ c x, At x (g.val (P.unit c)) (Q.unit c) := by
  obtain ⟨g,hg,e⟩ := h.factor (f := 𝟙 X) P.unit Q.unit (by
    intro x c hc
    rw [P.mono x c hc,map_zero]
    exact Submodule.zero_mem _)
  have hl : LocalMap g := hg
  refine ⟨⟨g,hl,?_⟩,e⟩
  intro x u hu
  obtain ⟨c,hc⟩ := P.initial x u hu
  have he := (Q.pres 0).at_eq ((hl.at_eq hc).trans (e c x))
  rw [Q.unit_closed] at he
  exact he.zero (Submodule.zero_mem _)

theorem step (n : ℕ) (h : Interpolates (Q.term (n+1))) (g : Candidate P Q n) :
    ∃ L : Candidate P Q (n+1),
      ∀ u x, At x (L.val (P.d n u)) (Q.d n (g.val u)) := by
  obtain ⟨L,hL,e⟩ := h.factor (f := 𝟙 X) (P.d n) ((Q.d n).comp g.val) g.property.2
  have hl : LocalMap L := hL
  refine ⟨⟨L,hl,?_⟩,e⟩
  intro x u hu
  obtain ⟨w,hw⟩ := P.lift n x u hu
  have he := (Q.pres (n+1)).at_eq ((hl.at_eq hw).trans (e w x))
  rw [LinearMap.comp_apply,Q.sq] at he
  exact he.zero (Submodule.zero_mem _)

variable (P Q)

def build (h : ∀ n, Interpolates (Q.term n)) : (n : ℕ) → Candidate P Q n
  | 0 => (first (h 0) P).choose
  | n+1 => (step n (h (n+1)) (build h n)).choose

def compare (h : ∀ n, Interpolates (Q.term n)) : Comparison P Q where
  map n := (build P Q h n).val
  pres n := (build P Q h n).property.1
  aug := (first (h 0) P).choose_spec
  comm n := (step n (h (n+1)) (build P Q h n)).choose_spec

end Comparison
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
