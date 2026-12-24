import ConjectureE.Gabber.CoverEqualizer

/-! # Maps between the double and triple affine overlaps -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct

namespace Cech
open Algebra.TensorProduct

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

abbrev Pair := S ⊗[R] S
abbrev Triple := S ⊗[R] (S ⊗[R] S)

abbrev fold : Pair R S →ₐ[R] S := Algebra.TensorProduct.lmul' R
abbrev i₁ : S →ₐ[R] Triple R S := includeLeft
abbrev p₂₃ : Pair R S →ₐ[R] Triple R S := includeRight
abbrev i₂ : S →ₐ[R] Triple R S := (p₂₃ R S).comp (first R S)
abbrev i₃ : S →ₐ[R] Triple R S := (p₂₃ R S).comp (second R S)

abbrev p₁₂ : Pair R S →ₐ[R] Triple R S :=
  Algebra.TensorProduct.lift (i₁ R S) (i₂ R S) (fun x y => Commute.all (i₁ R S x) (i₂ R S y))
abbrev p₁₃ : Pair R S →ₐ[R] Triple R S :=
  Algebra.TensorProduct.lift (i₁ R S) (i₃ R S) (fun x y => Commute.all (i₁ R S x) (i₃ R S y))

theorem fold_fst : (fold R S).comp (first R S) = AlgHom.id R _ := by ext; simp [fold,first]
theorem fold_snd : (fold R S).comp (second R S) = AlgHom.id R _ := by ext; simp [fold,second]

theorem p₁₂_fst : (p₁₂ R S).comp (first R S) = i₁ R S := by ext; simp [p₁₂,first]
theorem p₁₂_snd : (p₁₂ R S).comp (second R S) = i₂ R S := by ext; simp [p₁₂,second]
theorem p₁₃_fst : (p₁₃ R S).comp (first R S) = i₁ R S := by ext; simp [p₁₃,first]
theorem p₁₃_snd : (p₁₃ R S).comp (second R S) = i₃ R S := by ext; simp [p₁₃,second]

end Cech

end
end ConjectureE.Gabber
