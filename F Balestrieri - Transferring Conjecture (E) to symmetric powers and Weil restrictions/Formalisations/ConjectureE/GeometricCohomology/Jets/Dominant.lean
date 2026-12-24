import ConjectureE.GeometricCohomology.Jets.Lower

/-! # Dominant finite-type morphisms meet a parameter open -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open PrimeSpectrum Topology

theorem generic_neighborhood {X : Type} [TopologicalSpace X] {η : X}
    (hη : ∀ x : X, η ⤳ x) (S : Set X) (hS : IsConstructible S) :
    (η ∈ S → S ∈ 𝓝 η) ∧ (η ∉ S → Sᶜ ∈ 𝓝 η) := by
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    refine ⟨ho.mem_nhds,fun h => ?_⟩
    exact Filter.mem_of_superset Filter.univ_mem fun x _ hx => h ((hη x).mem_open ho hx)
  | union S _ T _ h g =>
    constructor
    · rintro (hs|ht)
      · exact Filter.mem_of_superset (h.1 hs) Set.subset_union_left
      · exact Filter.mem_of_superset (g.1 ht) Set.subset_union_right
    · intro hn
      rw [Set.compl_union]
      exact Filter.inter_mem (h.2 fun hs => hn (.inl hs)) (g.2 fun ht => hn (.inr ht))
  | compl S _ h =>
    refine ⟨h.2,?_⟩
    simpa using h.1

end
end ConjectureE.GeometricCohomology.Jet
