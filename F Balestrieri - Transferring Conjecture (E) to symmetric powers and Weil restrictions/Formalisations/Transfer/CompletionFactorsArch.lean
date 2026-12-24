import Transfer.PushdownComponents
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree

/-! # Archimedean places and tensor factors

For an embedding of F in ℝ or ℂ, the maximal ideals after scalar extension
are in bijection with the infinite places above the corresponding place.
At a complex base place the choice of embedding matters. We choose the
representative of each conjugate pair that extends the given embedding.
-/

open ConjectureEGeometry.ZeroCycles.Localization NumberField
open scoped ComplexConjugate
namespace ConjectureE.Transfer.CompletionFactors.Arch
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

private theorem extend_iso {D A B : Type} [Field D] [Field A] [Field B]
    [Algebra ℝ D] [Algebra ℝ A] [Algebra ℝ B] [Algebra.IsAlgebraic ℝ A] [IsAlgClosed B]
    (a : D →ₐ[ℝ] A) (b : D →ₐ[ℝ] B) :
    ∃ c : A →ₐ[ℝ] B, c.comp a = b := by
  letI : Algebra D A := a.toRingHom.toAlgebra
  letI : Algebra D B := b.toRingHom.toAlgebra
  haveI : IsScalarTower ℝ D A := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  haveI : IsScalarTower ℝ D B := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
  haveI : Algebra.IsAlgebraic D A := Algebra.IsAlgebraic.tower_top (K := ℝ) D
  let c : A →ₐ[D] B := IsAlgClosed.lift
  exact ⟨c.restrictScalars ℝ,AlgHom.ext (fun x => c.commutes x)⟩

private theorem extends_real {D : Type} [Field D] [Algebra ℝ D] (a b : D →ₐ[ℝ] ℂ) :
    ∀ x, ‖a x‖ = ‖b x‖ := by
  obtain ⟨c,rfl⟩ := extend_iso a b
  intro x
  rcases Complex.real_algHom_eq_id_or_conj c with rfl | rfl
  · rfl
  exact (Complex.norm_conj _).symm

private theorem extends_complex {D : Type} [Field D] [Algebra ℂ D]
    (a b : D →ₐ[ℂ] ℂ) : ∀ x, ‖a x‖ = ‖b x‖ := by
  intro x
  have h : algebraMap ℂ D (a x) = x := a.injective (a.commutes (a x))
  rw [← h,a.commutes,b.commutes]

variable {F L : Type} [Field F] [Field L] [Algebra F L]
    (A : Type) [Field A] [Algebra F A] [Algebra A ℂ]

attribute [local instance] Weil.rightFactor Pushdown.rightScalars

local notation "J" => Factor F A L
local notation "E" => FactorField F A L

def base (F : Type) [Field F] [Algebra F A] : F →+* ℂ :=
  (algebraMap A ℂ).comp (algebraMap F A)

variable [Module.Finite F L]

def embed (j : J) : E j →ₐ[A] ℂ := by
  letI : Module.Finite A (E j) := by infer_instance
  exact IsAlgClosed.lift

def extend (j : J) : L →+* ℂ :=
  (embed A j).toRingHom.comp (algebraMap L (E j))

def above (j : J) : InfinitePlace L := InfinitePlace.mk (extend A j)

theorem extend_comp (j : J) : (extend A j).comp (algebraMap F L) = base A F := by
  ext1 x
  change embed A j (algebraMap L (E j) (algebraMap F L x)) = algebraMap A ℂ (algebraMap F A x)
  rw [← IsScalarTower.algebraMap_apply F L _,IsScalarTower.algebraMap_apply F A _,
    AlgHom.commutes]

theorem above_comap (j : J) : (above A j).comap (algebraMap F L) =
    InfinitePlace.mk (base A F) := by
  rw [above,InfinitePlace.comap_mk,extend_comp]

private theorem uniq {i j : J} (a : E i →ₐ[A] ℂ) (b : E j →ₐ[A] ℂ)
    (h : ∀ x : L, a (algebraMap L (E i) x) = b (algebraMap L (E j) x)) :
    (⟨i,a⟩ : Σ r : J, E r →ₐ[A] ℂ) = ⟨j,b⟩ := by
  letI : Algebra F ℂ := (base A F).toAlgebra
  haveI : IsScalarTower F A ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (ConjectureE.Weil.factorEquiv (k := F) (K := L) (L := A) (Ω := ℂ)).injective
    (AlgHom.ext h)

private theorem above_surj
    (hn : ∀ (j : J) (a b : E j →ₐ[A] ℂ), ∀ x, ‖a x‖ = ‖b x‖)
    (w : InfinitePlace L) (hw : w.comap (algebraMap F L) = InfinitePlace.mk (base A F)) :
    ∃ j : J, above A j = w := by
  letI : Algebra F ℂ := (base A F).toAlgebra
  haveI : IsScalarTower F A ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨u,hu,hu'⟩ : ∃ u : L →+* ℂ, u.comp (algebraMap F L) = base A F ∧
      InfinitePlace.mk u = w := by
    have h : InfinitePlace.mk (w.embedding.comp (algebraMap F L)) = InfinitePlace.mk (base A F) :=
      by rw [← InfinitePlace.comap_mk,InfinitePlace.mk_embedding,hw]
    rcases InfinitePlace.mk_eq_iff.mp h with h | h
    · exact ⟨_,h,InfinitePlace.mk_embedding w⟩
    exact ⟨ComplexEmbedding.conjugate w.embedding,(ComplexEmbedding.conjugate_comp ..).trans h,
      (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w)⟩
  let φ : L →ₐ[F] ℂ := { u with commutes' := fun x => DFunLike.congr_fun hu x }
  obtain ⟨⟨j,a⟩,ha⟩ := (ConjectureE.Weil.factorEquiv (K := L) (L := A)).surjective φ
  refine ⟨j,InfinitePlace.ext _ _ fun x => ?_⟩
  have he : a (algebraMap L (E j) x) = u x := DFunLike.congr_fun ha x
  rw [← hu']
  exact (hn j (embed A j) a _).trans (congrArg norm he)

section Real

variable [Algebra F ℝ]

theorem real_surj (w : InfinitePlace L)
    (hw : w.comap (algebraMap F L) = InfinitePlace.mk (base ℝ F)) :
    ∃ j : Factor F ℝ L, above ℝ j = w :=
  above_surj ℝ (fun _ => extends_real) w hw

theorem real_inj : Function.Injective (above (F := F) (L := L) ℝ) := by
  intro i j h
  rcases InfinitePlace.mk_eq_iff.mp h with he | he
  · exact (Sigma.mk.inj (uniq ℝ (embed ℝ i) (embed ℝ j) fun x =>
      DFunLike.congr_fun he x)).1
  exact (Sigma.mk.inj (uniq ℝ (Complex.conjAe.toAlgHom.comp (embed ℝ i)) (embed ℝ j)
    fun x => DFunLike.congr_fun he x)).1

theorem real_embedding (j : Factor F ℝ L) (h : (above ℝ j).IsReal) :
    ComplexEmbedding.IsReal (embed ℝ j).toRingHom := by
  have he := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp h)
  have he' : Complex.conjAe.toAlgHom.comp (embed ℝ j) = embed ℝ j :=
    eq_of_heq (Sigma.mk.inj (uniq ℝ _ _ (i := j) (j := j) fun x => DFunLike.congr_fun he x)).2
  exact ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom he')

end Real

section Complex

variable [Algebra F ℂ]

theorem complex_surj (w : InfinitePlace L)
    (hw : w.comap (algebraMap F L) = InfinitePlace.mk (base ℂ F)) :
    ∃ j : Factor F ℂ L, above ℂ j = w :=
  above_surj ℂ (fun _ => extends_complex) w hw

theorem complex_inj (h : ¬ComplexEmbedding.IsReal (base ℂ F)) :
    Function.Injective (above (F := F) (L := L) ℂ) := by
  intro i j he
  rcases InfinitePlace.mk_eq_iff.mp he with he | he
  · exact (Sigma.mk.inj (uniq ℂ (embed ℂ i) (embed ℂ j) fun x =>
      DFunLike.congr_fun he x)).1
  apply (h (ComplexEmbedding.isReal_iff.mpr ?_)).elim
  have eq := congrArg (fun u : L →+* ℂ => u.comp (algebraMap F L)) he
  change (ComplexEmbedding.conjugate (extend ℂ i)).comp _ = (extend ℂ j).comp _ at eq
  rwa [ComplexEmbedding.conjugate_comp,extend_comp,extend_comp] at eq

end Complex
end
end ConjectureE.Transfer.CompletionFactors.Arch
