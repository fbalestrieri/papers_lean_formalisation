import ConjectureE.BrauerGeometry.GaloisBasis

/-! # Changing homogeneous coordinates over all extension fields -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

variable [Fintype ι]

def axes (A : Matrix ι ι L) (i : ι) : MvPolynomial ι L :=
  ∑ j, C (A i j) * X j

def linearSub (A : Matrix ι ι L) : MvPolynomial ι L →ₐ[L] MvPolynomial ι L :=
  aeval (axes A)

theorem axes_homogeneous (A : Matrix ι ι L) (i : ι) : (axes A i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_C _ (A i j)).mul (isHomogeneous_X L j)

theorem linear_homogeneous (A : Matrix ι ι L) {p : MvPolynomial ι L} (h : p.IsHomogeneous n) :
    (linearSub A p).IsHomogeneous n := by
  simpa only [one_mul] using h.aeval (axes A) (axes_homogeneous A)

theorem eval_linear (A : Matrix ι ι L) (φ : L →+* K) (x : ι → K) (p : MvPolynomial ι L) :
    eval₂Hom φ x (linearSub A p) = eval₂Hom φ ((A.map φ).mulVec x) p := by
  have E : (eval₂Hom φ x).comp (linearSub A).toRingHom = eval₂Hom φ ((A.map φ).mulVec x) := by
    ext i
    · simp [linearSub,algebraMap_eq]
    simp [linearSub,axes,Matrix.mulVec,dotProduct]
  exact DFunLike.congr_fun E p

theorem eval_linear_self (A : Matrix ι ι L) (x : ι → L) (p : MvPolynomial ι L) :
    eval x (linearSub A p) = eval (A.mulVec x) p := by
  exact eval_linear A (RingHom.id L) x p

theorem linear_inverse [DecidableEq ι] [Infinite L] {A B : Matrix ι ι L} (h : B*A = 1)
    (p : MvPolynomial ι L) :
    linearSub A (linearSub B p) = p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_linear_self,eval_linear_self,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem basis_expansion (b : Basis ι L (ι → L)) (x : ι → L) :
    ((Pi.basisFun L ι).toMatrix b).mulVec x = ∑ i, x i • b i := by
  ext i
  rw [Finset.sum_apply]
  change ∑ j, ((Pi.basisFun L ι).toMatrix b) i j * x j = _
  simp only [Basis.toMatrix_apply,Pi.basisFun_repr,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem Semilinear.fixed_matrix {T : Gal(L/F) → (ι → L) → (ι → L)} (h : Semilinear T)
    {b : Basis ι L (ι → L)} (hb : ∀ i σ, T σ (b i) = b i) (x : ι → L) (σ : Gal(L/F)) :
    T σ (((Pi.basisFun L ι).toMatrix b).mulVec x) =
      ((Pi.basisFun L ι).toMatrix b).mulVec (σ ∘ x) := by
  simp only [basis_expansion,h.sum,h.smul,hb,Function.comp_apply]

end
end ConjectureE.Gabber.Param.Veronese
