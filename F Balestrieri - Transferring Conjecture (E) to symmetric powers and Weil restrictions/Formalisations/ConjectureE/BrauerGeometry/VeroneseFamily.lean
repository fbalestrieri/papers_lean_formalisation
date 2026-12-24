import ConjectureE.Gabber.ProjectiveNormalization

/-! # Spanning homogeneous systems and recovery of projective coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.Gabber.Param.Veronese
open ProjectiveSpace Infinitesimal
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

/-- For a homogeneous system to embed by degree n, the mixed
monomials Xᵢ^(n−1) Xⱼ suffice. -/
structure Family (F : Fin (d+1) → MvPolynomial (Fin (m+1)) R) (n : ℕ) : Prop where
  pos : 0 < n
  hom : ∀ a, (F a).IsHomogeneous n
  spans : ∀ i j : Fin (m+1),
    MvPolynomial.X i ^ (n-1) * MvPolynomial.X j ∈ Submodule.span R (Set.range F)

theorem family_of_full (hn : 0 < n) (h : ∀ a, (F a).IsHomogeneous n)
    (hs : ∀ t : MvPolynomial (Fin (m+1)) R, t.IsHomogeneous n → t ∈ Submodule.span R (Set.range F)) :
    Family F n := by
  refine ⟨hn,h,fun i j => hs _ ?_⟩
  simpa only [one_mul,Nat.sub_add_cancel hn] using
    ((isHomogeneous_X R i).pow (n-1)).mul (isHomogeneous_X R j)

def values (F : Fin (d+1) → MvPolynomial (Fin (m+1)) R) (φ : R →+* S) (v : Fin (m+1) → S)
    (a : Fin (d+1)) : S :=
  eval₂Hom φ v (F a)

theorem eval_comp (φ : R →+* S) (ψ : S →+* T) (v : Fin (m+1) → S) :
    ψ.comp (eval₂Hom φ v) = eval₂Hom (ψ.comp φ) (ψ ∘ v) := by
  ext <;> simp

theorem values_comp (F : Fin (d+1) → MvPolynomial (Fin (m+1)) R) (φ : R →+* S) (ψ : S →+* T)
    (v : Fin (m+1) → S) :
    ψ ∘ values F φ v = values F (ψ.comp φ) (ψ ∘ v) :=
  funext fun a => DFunLike.congr_fun (eval_comp φ ψ v) (F a)

theorem eval_scaled_ring (φ : R →+* S) (v w : Fin (m+1) → S) (a : S)
    (h : ∀ i, w i = a * v i) {t : MvPolynomial (Fin (m+1)) R} (ht : t.IsHomogeneous n) :
    eval₂Hom φ w t = a ^ n * eval₂Hom φ v t := by
  change eval₂ φ w t = a ^ n * eval₂ φ v t
  rw [eval₂_eq,eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := ht.degree_eq_sum_deg_support hs
  simp only [h,mul_pow,Finset.prod_mul_distrib,hd,Finset.prod_pow_eq_pow_sum]
  ac_rfl

namespace Family
variable (H : Family F n)
include H

theorem scaled (φ : R →+* S) {v w : Fin (m+1) → S} (a : S)
    (h : ∀ i, w i = a * v i) (j : Fin (d+1)) :
    values F φ w j = a ^ n * values F φ v j :=
  eval_scaled_ring φ v w a h (H.hom j)

theorem covers (φ : R →+* S) (v : Fin (m+1) → S) {i : Fin (m+1)} (hi : v i = 1)
    (x : PrimeSpectrum S) : ∃ a, values F φ v a ∉ x.asIdeal := by
  by_contra! h
  have he : ∀ t ∈ Submodule.span R (Set.range F), eval₂Hom φ v t ∈ x.asIdeal := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨a,rfl⟩ := ht; exact h a
    | zero => rw [map_zero]; exact x.asIdeal.zero_mem
    | add f g _ _ hf hg => rw [map_add]; exact x.asIdeal.add_mem hf hg
    | smul r t _ ht => rw [eval₂Hom_smul,smul_eq_mul]; exact x.asIdeal.mul_mem_left _ ht
  have hh := he _ (H.spans i i)
  rw [map_mul,map_pow,eval₂Hom_X',hi,one_pow,mul_one] at hh
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)

theorem recover (φ : R →+* S) {v w : Fin (m+1) → S} {c : S}
    (h : ∀ a, values F φ w a = c * values F φ v a)
    {j : Fin (m+1)} (hj : w j = 1) :
    ∀ a, w a = c * v j ^ (n-1) * v a := by
  have he : ∀ t ∈ Submodule.span R (Set.range F),
      eval₂Hom φ w t = c * eval₂Hom φ v t := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact h i
    | zero => simp
    | add f g _ _ hf hg => rw [map_add,map_add,hf,hg,mul_add c]
    | smul r t _ ht =>
      rw [eval₂Hom_smul,eval₂Hom_smul,smul_eq_mul,smul_eq_mul,ht,mul_left_comm]
  intro a
  simpa only [map_mul,map_pow,eval₂Hom_X',hj,one_pow,one_mul,mul_assoc]
    using he _ (H.spans j a)

end Family

end
end ConjectureE.Gabber.Param.Veronese
