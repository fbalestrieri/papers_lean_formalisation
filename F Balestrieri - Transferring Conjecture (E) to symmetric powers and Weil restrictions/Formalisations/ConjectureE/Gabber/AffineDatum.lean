import ConjectureE.Gabber.TripleAffine

/-! # Affine descent from explicit transition maps on a triple overlap -/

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

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M P Q : Type} [AddCommGroup M] [Module S M] [AddCommGroup P] [Module (Pair R S) P]
    [AddCommGroup Q] [Module (Triple R S) Q]

/-- Covariant section maps to the two factors, with a diagonal retraction
and three compatible maps to the triple tensor product. -/
structure Datum (R S M P Q : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [AddCommGroup P] [Module (Pair R S) P]
    [AddCommGroup Q] [Module (Triple R S) Q] where
  fst : M → P
  snd : M → P
  diag : P → M
  firstTwo : P → Q
  outer : P → Q
  lastTwo : P → Q
  lin₁ : LinearOver (first R S).toRingHom fst
  lin₂ : Cartesian (second R S).toRingHom snd
  linδ : LinearOver (fold R S).toRingHom diag
  lin₁₂ : LinearOver (R := Pair R S) (S := Triple R S) (p₁₂ R S).toRingHom firstTwo
  lin₁₃ : LinearOver (R := Pair R S) (S := Triple R S) (p₁₃ R S).toRingHom outer
  lin₂₃ : Cartesian (R := Pair R S) (S := Triple R S) (p₂₃ R S).toRingHom lastTwo
  diag₁ : ∀ m, diag (fst m) = m
  diag₂ : ∀ m, diag (snd m) = m
  at₁ : ∀ m, firstTwo (fst m) = outer (fst m)
  at₂ : ∀ m, firstTwo (snd m) = lastTwo (fst m)
  at₃ : ∀ m, outer (snd m) = lastTwo (snd m)

namespace Datum

variable (D : Datum R S M P Q) [Module R M] [IsScalarTower R S M]
    [Module S P] [IsScalarTower S (Pair R S) P]

def pairEquiv : (S ⊗[R] M) ≃ₗ[S] P := (D.lin₂.tensor_equiv (R := R) (S := S) (A := S)).choose

theorem pair_apply (s : S) (m : M) :
    D.pairEquiv (s ⊗ₜ[R] m) = (first R S) s • D.snd m :=
  (D.lin₂.tensor_equiv (R := R) (S := S) (A := S)).choose_spec s m

theorem pair_one (m : M) : D.pairEquiv ((1 : S) ⊗ₜ[R] m) = D.snd m := by
  rw [pair_apply,map_one,one_smul]

def coaction : M →ₗ[S] S ⊗[R] M :=
  D.pairEquiv.symm.toLinearMap.comp
    ({ toFun := D.fst, map_add' := D.lin₁.add
       map_smul' := by
         intro s m
         change D.fst (s • m) = s • D.fst m
         rw [D.lin₁.smul]
         exact IsScalarTower.algebraMap_smul (Pair R S) s (D.fst m) } : M →ₗ[S] P)

theorem coaction_pair (m : M) : D.pairEquiv (D.coaction m) = D.fst m :=
  D.pairEquiv.apply_symm_apply _

theorem retract (t : S ⊗[R] M) : Coaction.multiply R S M t = D.diag (D.pairEquiv t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,D.linδ.zero]
  | add x y hx hy => rw [map_add,map_add,D.linδ.add,hx,hy]
  | tmul s m =>
    have h : (fold R S) ((first R S) s) = s := DFunLike.congr_fun (fold_fst R S) s
    rw [Coaction.multiply_tmul,pair_apply,D.linδ.smul,D.diag₂]
    exact congrArg (· • m) h.symm

theorem counit (m : M) : Coaction.multiply R S M (D.coaction m) = m := by
  rw [D.retract,D.coaction_pair,D.diag₁]

end Datum
end Cech

end
end ConjectureE.Gabber
