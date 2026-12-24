import ConjectureE.LocalPoints.ProjectiveLocalPoints

/-! # Weak approximation with a finite collection of auxiliary conditions -/

open Filter Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.LocalApproximation
open ZeroCycle Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι : Type}

/-- Nonempty open conditions at finitely many places of the rational field. -/
structure LocalBox (ι : Type) where
  places : Set (Place ℚ)
  finite : places.Finite
  sets : ∀ v : Place ℚ, Set (ι → v.FieldAt)
  opened : ∀ v, IsOpen (sets v)
  meets : ∀ v, (sets v).Nonempty

namespace LocalBox

def holds (B : LocalBox ι) (t : ι → ℚ) : Prop :=
  ∀ v ∈ B.places, localize t v ∈ B.sets v

def empty (ι : Type) : LocalBox ι :=
  ⟨∅,Set.finite_empty,fun _ => Set.univ,fun _ => isOpen_univ,fun _ => Set.univ_nonempty⟩

theorem exists_good (B : LocalBox ι) (P : MvPolynomial ι ℚ) (hp : P ≠ 0) :
    ∃ t, MvPolynomial.eval t P ≠ 0 ∧ B.holds t := by
  obtain ⟨a,ha⟩ : ∃ a : ι → ℚ, MvPolynomial.eval a P ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  obtain ⟨t,ht,mem⟩ := approximate_open P a ha _ B.finite (fun v => B.sets v.val)
    (fun v => B.opened v.val) (fun v => B.meets v.val)
  exact ⟨t,ht,fun v hv => mem ⟨v,hv⟩⟩

end LocalBox

def DenseParameters (P : MvPolynomial ι ℚ) (H : (ι → ℚ) → Prop) : Prop :=
  ∀ B : LocalBox ι, ∃ t, MvPolynomial.eval t P ≠ 0 ∧ B.holds t ∧ H t

end
end ConjectureE.LocalApproximation
