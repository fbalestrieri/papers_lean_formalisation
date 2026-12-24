import ConjectureE.GeometricCohomology.TupleNaturality

/-! # Locality of the subdivision and prism operators -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

def Closed (b : Centre A) (s : Set A) : Prop :=
  ∀ n (v : Tuple A n), (∀ i, v i ∈ s) → b n v ∈ s

variable {s : Set A}

theorem prepend_mem {a : A} (ha : a ∈ s) {v : Tuple A n} (hv : ∀ i, v i ∈ s)
    (i : Fin (n+2)) : prepend a v i ∈ s := by
  cases i using Fin.cases
  · exact ha
  · simp [prepend,hv]

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
