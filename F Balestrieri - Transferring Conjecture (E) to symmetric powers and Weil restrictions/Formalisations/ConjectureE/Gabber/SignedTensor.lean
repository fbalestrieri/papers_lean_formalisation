import ConjectureE.Gabber.LocalFactors

/-! # Tensoring two pairs of maps inverse up to a scalar -/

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
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

namespace Factors

open TensorProduct

variable {Q : Type} [AddCommGroup Q] [Module R Q]

/-- The signed tensor differential from even to odd terms. -/
def cross (f : M →ₗ[R] N) (g : N →ₗ[R] M) (i : P →ₗ[R] Q) (j : Q →ₗ[R] P) :
    ((M ⊗[R] P) × (N ⊗[R] Q)) →ₗ[R] ((N ⊗[R] P) × (M ⊗[R] Q)) :=
  ((TensorProduct.map f LinearMap.id).coprod (-(TensorProduct.map (LinearMap.id : N →ₗ[R] N) j))).prod
    ((TensorProduct.map LinearMap.id i).coprod (TensorProduct.map g LinearMap.id))

theorem square {a b : R} {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    {i : P →ₗ[R] Q} {j : Q →ₗ[R] P}
    (hf : g.comp f = a • LinearMap.id) (hg : f.comp g = a • LinearMap.id)
    (hi : j.comp i = b • LinearMap.id) (hj : i.comp j = b • LinearMap.id) :
    (cross g f (-i) (-j)).comp (cross f g i j) = (a+b) • LinearMap.id := by
  have H (x : M) : g (f x) = a • x := LinearMap.congr_fun hf x
  have G (x : N) : f (g x) = a • x := LinearMap.congr_fun hg x
  have I (x : P) : j (i x) = b • x := LinearMap.congr_fun hi x
  have J (x : Q) : i (j x) = b • x := LinearMap.congr_fun hj x
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro x y
    simp [cross,LinearMap.prod_apply,Function.prod,H,I,tmul_neg,← smul_tmul',add_smul]
  · apply TensorProduct.ext'
    intro x y
    simp [cross,LinearMap.prod_apply,Function.prod,G,J,tmul_neg,← smul_tmul',add_smul,add_comm]

open KZero

variable {A B C D : FinProj R} {a b : R}

theorem scale (ha : Factors A B a) (c : R) : Factors A B (c*a) := by
  obtain ⟨f,g,hf,hg⟩ := ha
  exact ⟨c • f,g,by rw [LinearMap.comp_smul,hf,mul_smul],by rw [LinearMap.smul_comp,hg,mul_smul]⟩

theorem tensor (ha : Factors A B a) (hb : Factors C D b) :
    Factors ((A.tensor C).sum (B.tensor D)) ((B.tensor C).sum (A.tensor D)) (a+b) := by
  obtain ⟨f,g,hf,hg⟩ := ha
  obtain ⟨i,j,hi,hj⟩ := hb
  refine ⟨cross f g i j,cross g f (-i) (-j),square hf hg hi hj,?_⟩
  have H := square (b := b) hg hf (i := -i) (j := -j) (by simp [hi]) (by simp [hj])
  simpa only [neg_neg] using H

theorem unit (ha : Factors A B 1) : cl A = cl B := by
  obtain ⟨f,g,hf,hg⟩ := ha
  rw [one_smul] at hf hg
  exact congr (LinearEquiv.ofLinear f g hg hf)

end Factors

end
end ConjectureE.Gabber
