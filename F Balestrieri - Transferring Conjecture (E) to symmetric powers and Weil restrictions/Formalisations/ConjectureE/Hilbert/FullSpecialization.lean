import ConjectureE.Hilbert.GaloisModel
import ConjectureE.Hilbert.HilbertSpecialization

/-! # Simultaneous full specialization of Galois covers -/

open Polynomial
namespace ConjectureE.Hilbert
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι : Type} {P : Parameters ι}

/-- A condition containing a basic Hilbert subset of the principal open. -/
def Large (P : Parameters ι) (H : (ι → ℚ) → Prop) : Prop :=
  ∃ (I : Type) (_ : Finite I) (F : I → (Parameters ι)[X]), (∀ i, Obstruction (F i)) ∧
    ∀ t, MvPolynomial.eval t P ≠ 0 →
      (∀ i (r : ℚ), eval r ((F i).map (MvPolynomial.eval t)) ≠ 0) → H t

namespace Large

theorem mono {H K : (ι → ℚ) → Prop} (h : Large P H)
    (e : ∀ t, MvPolynomial.eval t P ≠ 0 → H t → K t) : Large P K := by
  obtain ⟨I,fi,F,m,h⟩ := h
  exact ⟨I,fi,F,m,fun t ht no => e t ht (h t ht no)⟩

theorem dense [Finite ι] {H : (ι → ℚ) → Prop} (h : Large P H) (hp : P ≠ 0) :
    DenseParameters P H := by
  intro B
  obtain ⟨I,fi,F,m,h⟩ := h
  obtain ⟨t,ht,bt,no⟩ := simultaneous hp m B
  exact ⟨t,ht,bt,h t ht no⟩

end Large

end
end ConjectureE.Hilbert
