import ConjectureE.ComparisonTheory.UniformNormalization

/-! # Uniform finite projections with chosen terms up to first order -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

def combo (u : J → A) (t : J → k) : A := ∑ j, algebraMap k A (t j) * u j

def perturb (w : ι → A) (b : A) (c : ι → k) (i : ι) := w i - algebraMap k A (c i) * b

theorem uniform [Algebra.FiniteType k A] [Nontrivial A]
    (x v : ι → A) (u : J → A) (h : ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range x)) a) :
    ∃ N : ι → ℕ, (∀ i, 1 < N i) ∧ ∀ (t : J → k) (c : ι → k),
      (evals (perturb (fun i => v i - x i ^ N i) (combo u t) c)).toRingHom.Finite := by
  let z (i : ι) : MvPolynomial (ι × J) A :=
    MvPolynomial.C (v i) - ∑ j, MvPolynomial.X (i,j) * MvPolynomial.C (u j)
  obtain ⟨N,hN,hf⟩ := universal x z h
  refine ⟨N,hN,fun t c => ?_⟩
  let r (a : ι × J) := c a.1 * t a.2
  have he : perturb (fun i => v i - x i ^ N i) (combo u t) c =
      fun i => MvPolynomial.eval (algebraMap k A ∘ r) (z i) - x i ^ N i := by
    funext i
    simp only [perturb,combo,z,map_sub,map_sum,map_mul,MvPolynomial.eval_C,
      MvPolynomial.eval_X,Function.comp_apply,r,Finset.mul_sum,mul_assoc]
    exact sub_right_comm ..
  rw [he]
  exact hf r

theorem squared (m : Ideal A) (u : J → A) (hu : ∀ j, u j ∈ m ^ 2)
    (t : J → k) : combo u t ∈ m ^ 2 :=
  Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hu j))

theorem fixed [Algebra.FiniteType k A] (e : A →ₐ[k] k)
    (hd : ringKrullDim A ≤ n) (v : Fin n → A) (u : J → A) :
    ∃ w : Fin n → A, (∀ i, w i - v i ∈ RingHom.ker e ^ 2) ∧
      ∀ (t : J → k) (c : Fin n → k), (evals (perturb w (combo u t) c)).toRingHom.Finite := by
  haveI : Nontrivial A := e.toRingHom.domain_nontrivial
  obtain ⟨x,hx,h⟩ := centred hd e
  obtain ⟨N,hN,hf⟩ := uniform x v u h
  refine ⟨_,fun i => ?_,hf⟩
  rw [sub_right_comm,sub_self,zero_sub]
  exact (RingHom.ker e ^ 2 : Ideal A).neg_mem
    ((Ideal.pow_le_pow_right (hN i)) (Ideal.pow_mem_pow (RingHom.mem_ker.mpr (hx i)) (N i)))

end
end ConjectureE.ComparisonTheory.Projection
