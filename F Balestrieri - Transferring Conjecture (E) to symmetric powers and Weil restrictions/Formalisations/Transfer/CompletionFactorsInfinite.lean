import Transfer.CompletionFactorsBasic

/-! # The named completions at archimedean places -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
namespace ConjectureE.Transfer.CompletionFactors
open Adelic.Arithmetic Brauer
noncomputable section

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 350000

attribute [local instance] Weil.rightFactor

variable {F : Type} [Field F] [NumberField F]
    (L : Type) [Field L] [NumberField L] [Algebra F L] (v : InfinitePlace F)

private theorem compatible_of_ring (t : Place F) (j : Factor F t.FieldAt L) (w : Place L)
    (e : FactorField F t.FieldAt L j ≃+* w.FieldAt)
    (he : ∀ x : L, e (algebraMap L (FactorField F t.FieldAt L j) x) = algebraMap L w.FieldAt x)
    (hc : @Continuous _ _ (fieldTopology t) (fieldTopology w)
      (fun a : t.FieldAt => e (algebraMap t.FieldAt (FactorField F t.FieldAt L j) a)))
    (hi : ∀ b : FieldBr (FactorField F t.FieldAt L j),
      canonical F t (corestrict (K := t.FieldAt) b) =
        canonical L w (brauerPullback (Spec.map (CommRingCat.ofHom e.toRingHom)) b)) :
    Compatible L t j w := ⟨AlgEquiv.ofRingEquiv he,hc,hi⟩

def realIdentification (hv : v.IsReal) : Identification L (.real v hv) := by
  letI : Algebra F ℝ := (InfinitePlace.embedding_of_isReal hv).toAlgebra
  have he : Arch.base ℝ F = v.embedding :=
    RingHom.ext fun x => InfinitePlace.embedding_of_isReal_apply hv x
  have hm : InfinitePlace.mk (Arch.base ℝ F) = v :=
    (congrArg InfinitePlace.mk he).trans (InfinitePlace.mk_embedding v)
  refine { loc := fun j => infinite (Arch.above ℝ j)
           inj := fun _ _ h => Arch.real_inj (infinite_injective h)
           liesOver := ?_
           cover := ?_
           compatible := ?_ }
  · intro j
    rw [below_infinite,Arch.above_comap,hm,infinite_real hv]
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := infinite_above (hw.trans (infinite_real hv).symm)
    obtain ⟨j,hj⟩ := Arch.real_surj u (hu.trans hm.symm)
    exact ⟨j,congrArg infinite hj⟩
  · intro j
    rcases (Arch.above ℝ j).isReal_or_isComplex with h | h
    · rw [infinite_real h]
      let E := FactorField F ℝ L j
      haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℝ E).injective
      let e := Arch.realIso j h
      refine compatible_of_ring L _ _ _ e.toRingEquiv
        (Arch.realIso_right j h) ?_ (real_corestrict v hv _ h e)
      change Continuous (fun a : ℝ => e (algebraMap ℝ E a))
      rw [show (fun a : ℝ => e (algebraMap ℝ E a)) = id from funext (fun a => e.commutes a)]
      exact continuous_id
    · rw [infinite_complex h]
      obtain ⟨e,he',hc⟩ := Arch.complex_iso_description ℝ j (fun t => ⟨t,rfl⟩) h
      refine compatible_of_ring L _ _ _ e he' ?_ (complex_corestrict (.real v hv) _ h e)
      change Continuous (fun a : ℝ => e (algebraMap ℝ (FactorField F ℝ L j) a))
      rcases hc with h₁ | h₂
      · simp only [h₁]
        exact Complex.continuous_ofReal
      · simp only [h₂]
        exact Complex.continuous_ofReal.star

def complexIdentification (hv : v.IsComplex) : Identification L (.complex v hv) := by
  letI : Algebra F ℂ := v.embedding.toAlgebra
  have he : Arch.base ℂ F = v.embedding := rfl
  have hm : InfinitePlace.mk (Arch.base ℂ F) = v :=
    (congrArg InfinitePlace.mk he).trans (InfinitePlace.mk_embedding v)
  have hc : ¬ComplexEmbedding.IsReal (Arch.base ℂ F) := InfinitePlace.isComplex_iff.mp hv
  refine { loc := fun j => infinite (Arch.above ℂ j)
           inj := fun _ _ h => Arch.complex_inj hc (infinite_injective h)
           liesOver := ?_
           cover := ?_
           compatible := ?_ }
  · intro j
    rw [below_infinite,Arch.above_comap,hm,infinite_complex hv]
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := infinite_above (hw.trans (infinite_complex hv).symm)
    obtain ⟨j,hj⟩ := Arch.complex_surj u (hu.trans hm.symm)
    exact ⟨j,congrArg infinite hj⟩
  · intro j
    have h : (Arch.above ℂ j).IsComplex := InfinitePlace.IsComplex.of_comap
      (algebraMap F L) (by rw [Arch.above_comap,hm]; exact hv)
    rw [infinite_complex h]
    obtain ⟨e,he',hc'⟩ := Arch.complex_iso_description ℂ j (fun t => ⟨↑t,rfl⟩) h
    refine compatible_of_ring L _ _ _ e he' ?_ (complex_corestrict (.complex v hv) _ h e)
    change Continuous (fun a : ℂ => e (algebraMap ℂ (FactorField F ℂ L j) a))
    rcases hc' with h₁ | h₂
    · simp only [h₁]
      exact continuous_id
    · simp only [h₂]
      exact continuous_id.star

end
end ConjectureE.Transfer.CompletionFactors
