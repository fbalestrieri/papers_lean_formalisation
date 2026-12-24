import ConjectureE.BrauerGeometry.VeroneseEmbedding

/-! # Polynomial systems and relative projective embeddings after base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.Gabber.Param.Veronese
open ProjectiveSpace Infinitesimal SheafLift SheafLift.RootTrace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {m d n : ℕ} {X Y Z : Scheme.{0}}
    {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]

variable {F : Fin (d+1) → MvPolynomial (Fin (m+1)) R}
open MvPolynomial

open BrauerGeometry.Image

def mapped (F : Fin (d+1) → MvPolynomial (Fin (m+1)) R) (f : R →+* S) :=
  fun i => MvPolynomial.map f (F i)

theorem values_mapped (F : Fin (d+1) → MvPolynomial (Fin (m+1)) R) (f : R →+* S)
    (ψ : S →+* T) (v : Fin (m+1) → T) :
    values (mapped F f) ψ v = values F (ψ.comp f) v :=
  funext fun i => eval₂_map f v ψ (F i)

theorem Family.base (H : Family F n) (f : R →+* S) : Family (mapped F f) n := by
  refine ⟨H.pos,fun i => (H.hom i).map f,fun i j => ?_⟩
  have E : ∀ t ∈ Submodule.span R (Set.range F),
      MvPolynomial.map f t ∈ Submodule.span S (Set.range (mapped F f)) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul a t _ ht =>
      rw [smul_eq_C_mul,map_mul,map_C,C_mul']
      exact Submodule.smul_mem _ _ ht
  simpa only [map_mul,map_pow,map_X] using E _ (H.spans i j)

end
end ConjectureE.Gabber.Param.Veronese
