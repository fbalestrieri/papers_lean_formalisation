import Transfer.WeilBaseTensor

/-! # Grouping geometric embeddings for an arbitrary field decomposition -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.WeilEvaluation ConjectureEGeometry.ZeroCycles
noncomputable section

namespace ConjectureE.Transfer.Weil.TensorFactors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 3500
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
  (A : TensorFactors k K L F)

open ConjectureE.Weil
open scoped TensorProduct

variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]

/-- Every embedding of one factor restricts to an embedding of K. -/
def restrictEmbedding (w : Σ i, F i →ₐ[L] Ω) : K →ₐ[k] Ω :=
  (AlgHom.liftEquiv k L K Ω).symm
    (w.2.comp ((Pi.evalAlgHom L F w.1).comp A.equiv.toAlgHom))

theorem restrictEmbedding_apply (i : I) (a : F i →ₐ[L] Ω) (x : K) :
    A.restrictEmbedding ⟨i,a⟩ x = a (algebraMap K (F i) x) :=
  congrArg a (A.right i x)

theorem restrictEmbedding_triangle (i : I) (a : F i →ₐ[L] Ω) :
    fieldMap a ≫ scalarMap (k := K) (F i) = fieldMap (A.restrictEmbedding ⟨i,a⟩) := by
  unfold fieldMap scalarMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun x => (A.restrictEmbedding_apply i a x).symm))

theorem restrictEmbedding_injective :
    Function.Injective (A.restrictEmbedding (Ω := Ω)) := by
  classical
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have H (v : ∀ i, F i) : a (v i) = b (v j) := by
    have e := (AlgHom.liftEquiv k L K Ω).symm.injective h
    have d := DFunLike.congr_fun e (A.equiv.symm v)
    change a (A.equiv (A.equiv.symm v) i) = b (A.equiv (A.equiv.symm v) j) at d
    rwa [AlgEquiv.apply_symm_apply] at d
  have he : j = i := by
    by_contra hji
    have e := H (Function.update (fun i => (0 : F i)) i 1)
    rw [Function.update_self,Function.update_of_ne hji,map_one,map_zero] at e
    exact one_ne_zero e
  subst j
  have hab : a = b := by
    apply AlgHom.ext
    intro x
    simpa using H (Function.update (fun i => (0 : F i)) i x)
  rw [hab]

variable [Fintype I] [∀ i, Module.Finite L (F i)]

include A in
theorem sum_finrank : ∑ i, Module.finrank L (F i) = Module.finrank k K := by
  rw [← Module.finrank_pi_fintype,← A.equiv.toLinearEquiv.finrank_eq,Module.finrank_baseChange]

/-- The bijection used in the proof of Lemma 4.1(iv). -/
def embeddings [CharZero k] [CharZero L] [Module.Finite k K] [IsAlgClosed Ω] :
    (Σ i, F i →ₐ[L] Ω) ≃ (K →ₐ[k] Ω) := by
  refine Equiv.ofBijective A.restrictEmbedding
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨A.restrictEmbedding_injective,?_⟩)
  rw [Fintype.card_sigma,AlgHom.card,← A.sum_finrank]
  exact Finset.sum_congr rfl fun i _ => AlgHom.card _ _ _

end ConjectureE.Transfer.Weil.TensorFactors
