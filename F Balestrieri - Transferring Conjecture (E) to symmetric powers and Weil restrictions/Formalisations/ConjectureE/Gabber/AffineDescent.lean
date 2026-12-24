import ConjectureE.Gabber.AffineDatum

/-! # Effectiveness of affine module descent from triple compatibility -/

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

namespace Datum

variable (D : Datum R S M P Q) [Module R M] [IsScalarTower R S M]
    [Module S P] [IsScalarTower S (Pair R S) P]

variable [Module R P] [IsScalarTower R S P] [IsScalarTower R (Pair R S) P] [Module S Q] [IsScalarTower S (Triple R S) Q]

def tripleEquiv : (S ⊗[R] P) ≃ₗ[S] Q :=
  (D.lin₂₃.tensor_equiv (R := R) (S := S) (A := Pair R S)).choose

omit [Module R M] [IsScalarTower R S M] [Module S P] [IsScalarTower S (Pair R S) P]
    [IsScalarTower R S P] in
theorem triple_apply (s : S) (p : P) :
    D.tripleEquiv (s ⊗ₜ[R] p) = (i₁ R S) s • D.lastTwo p :=
  (D.lin₂₃.tensor_equiv (R := R) (S := S) (A := Pair R S)).choose_spec s p

def detect : (S ⊗[R] (S ⊗[R] M)) ≃ₗ[S] Q :=
  (LinearEquiv.baseChange R S _ _ (D.pairEquiv.restrictScalars R)).trans D.tripleEquiv

theorem detect_tmul (s : S) (x : S ⊗[R] M) :
    D.detect (s ⊗ₜ[R] x) = i₁ R S s • D.lastTwo (D.pairEquiv x) := by
  rw [detect,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,LinearEquiv.restrictScalars_apply]
  exact D.triple_apply s _

theorem compare (x : S ⊗[R] M) :
    D.detect ((Coaction.diff D.coaction).baseChange S x) =
      D.firstTwo (D.pairEquiv x) - D.outer (D.pairEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [D.lin₁₂.zero,D.lin₁₃.zero]
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,D.lin₁₂.add,D.lin₁₃.add]
    abel
  | tmul s m =>
    rw [LinearMap.baseChange_tmul,detect_tmul]
    change i₁ R S s • D.lastTwo (D.pairEquiv (D.coaction m - 1 ⊗ₜ[R] m)) = _
    have hl : ∀ a b, D.lastTwo (a - b) = D.lastTwo a - D.lastTwo b :=
      map_sub D.lin₂₃.lin.linear
    rw [map_sub,coaction_pair,pair_one,hl,smul_sub,pair_apply,D.lin₁₂.smul,D.lin₁₃.smul,D.at₂,D.at₃]
    have e : (p₁₂ R S).toRingHom ((first R S) s) = i₁ R S s := DFunLike.congr_fun (p₁₂_fst R S) s
    have e' : (p₁₃ R S).toRingHom ((first R S) s) = i₁ R S s := DFunLike.congr_fun (p₁₃_fst R S) s
    rw [e,e']

theorem descent : Coaction.Descent D.coaction where
  counit := D.counit
  coassoc x := by
    apply D.detect.injective
    rw [compare,coaction_pair,map_zero,D.at₁,sub_self]

omit [Module R M] [IsScalarTower R S M] [Module S P] [IsScalarTower S (Pair R S) P]
    [Module R P] [IsScalarTower R S P] [IsScalarTower R (Pair R S) P]
    [Module S Q] [IsScalarTower S (Triple R S) Q] in
theorem effective [Module.Flat R S] (D : Datum R S M P Q) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module R L) (u : L → M),
      Cartesian (algebraMap R S) u ∧ ∀ x, x ∈ Set.range u ↔ D.fst x = D.snd x := by
  letI := Module.compHom M (algebraMap R S)
  haveI : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := Module.compHom P (first R S).toRingHom
  haveI : IsScalarTower S (Pair R S) P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := Module.compHom P (algebraMap R (Pair R S))
  haveI : IsScalarTower R (Pair R S) P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI := IsScalarTower.to₁₂₄ R S (Pair R S) P
  letI := Module.compHom Q (i₁ R S).toRingHom
  haveI : IsScalarTower S (Triple R S) Q :=
    IsScalarTower.of_algebraMap_smul (R := S) (A := Triple R S) (M := Q) fun _ _ => rfl
  let F := LinearMap.ker (Coaction.diff D.coaction)
  refine ⟨F,_,_,F.subtype,Cartesian.of_base (D.descent.effective D.coaction),?_⟩
  intro x
  have he : x ∈ Set.range F.subtype ↔ x ∈ F :=
    ⟨by rintro ⟨y,rfl⟩; exact y.property,fun a => ⟨⟨x,a⟩,rfl⟩⟩
  rw [he,LinearMap.mem_ker,Coaction.diff,LinearMap.sub_apply,sub_eq_zero]
  change D.coaction x = ((1 : S) ⊗ₜ[R] x) ↔ _
  rw [← D.pairEquiv.injective.eq_iff,D.coaction_pair,D.pair_one]

end Datum
end Cech

end
end ConjectureE.Gabber
