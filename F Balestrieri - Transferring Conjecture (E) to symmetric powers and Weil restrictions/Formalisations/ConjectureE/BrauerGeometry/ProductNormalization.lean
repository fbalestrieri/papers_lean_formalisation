import ConjectureE.BrauerGeometry.ProductGenericSheet

/-! # Extending a finite étale sheet induced by a proper target -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift CurveMap ChowFiniteOrder
variable {k : Type} [Field k] {X V T U Y Z S : Scheme.{0}}

theorem open_square (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (g : S ⟶ U) [IsFinite g] :
    IsPullback (g ≫ j).toNormalization g (g ≫ j).fromNormalization j := by
  let u := g ≫ j
  let a := pullback.lift (𝟙 S) g (Category.id_comp u)
  have ha : a ≫ pullback.fst u j = 𝟙 _ := pullback.lift_fst ..
  have hb : a ≫ pullback.snd u j = g := pullback.lift_snd ..
  haveI : IsIso a := ⟨pullback.fst u j,ha,by
    apply (cancel_mono (pullback.fst u j)).mp
    rw [Category.assoc,ha,Category.comp_id,Category.id_comp]⟩
  haveI : IsFinite (pullback.snd u j) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite a,hb]
    infer_instance
  let d := a ≫ (pullback.snd u j).toNormalization ≫ u.normalizationPullback j
  refine IsPullback.of_iso_pullback ⟨u.toNormalization_fromNormalization⟩ (asIso d) ?_ ?_
  · change (a ≫ _ ≫ _) ≫ _ = _
    rw [Category.assoc,Category.assoc,u.toNormalization_normalizationPullback_fst,
      ← Category.assoc,ha,Category.id_comp]
  · change (a ≫ _ ≫ _) ≫ _ = _
    rw [Category.assoc,Category.assoc,u.normalizationPullback_snd,Scheme.Hom.toNormalization_fromNormalization,hb]

theorem etale_on_charts (u : S ⟶ X) [QuasiCompact u] [QuasiSeparated u]
    (h : ∀ (A : X.Opens), IsAffineOpen A → ∀ [Nonempty A],
      letI := (u.app A).hom.toAlgebra
      Algebra.Etale Γ(X,A) (integralClosure Γ(X,A) Γ(S,u ⁻¹ᵁ A))) : Etale u.fromNormalization := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale)
  intro x
  obtain ⟨A,hA,hx,-⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty A := ⟨x,hx⟩
  refine ⟨A,hx,?_⟩
  let i : X.affineOpens := ⟨A,hA⟩
  let e := IsOpenImmersion.isoOfRangeEq (u.fromNormalization ⁻¹ᵁ A).ι
    (u.normalizationOpenCover.f i) (by simpa using congr($(u.fromNormalization_preimage i).1))
  haveI : Etale (u.normalizationOpenCover.f i ≫ u.fromNormalization) := by
    rw [u.ι_fromNormalization]
    haveI : Etale (Spec.map (u.normalizationDiagramMap.app (.op i))) := by
      apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      letI := (u.app A).hom.toAlgebra
      exact RingHom.etale_algebraMap.mpr (h A hA)
    infer_instance
  haveI : Etale ((u.fromNormalization ⁻¹ᵁ A).ι ≫ u.fromNormalization) := by
    rw [← show e.hom ≫ _ = _ from IsOpenImmersion.isoOfRangeEq_hom_fac ..,Category.assoc]
    infer_instance
  haveI : Etale ((u.fromNormalization ∣_ A) ≫ A.ι) := by
    simpa using this
  exact Etale.of_comp _ A.ι

/-- For a rational map from a smooth variety to a proper target, every
integral finite étale sheet in the pullback of a finite étale cover of
the target extends by normalization across the complement. -/
theorem extend_cover [CharZero k] [IsIntegral X] (p : X ⟶ space k) [Smooth p]
    [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : Y ⟶ space k) [IsProper s] (a : U ⟶ Y) (ha : a ≫ s = j ≫ p)
    (f : T ⟶ Y) [IsFinite f] [Etale f] [IsIntegral S] (g : S ⟶ U) [IsFinite g] [Etale g]
    (t : S ⟶ T) (ht : t ≫ f = g ≫ a) [Mono (pullback.lift t g ht)] :
    IsFinite (g ≫ j).fromNormalization ∧ Etale (g ≫ j).fromNormalization ∧
    IsIntegral (g ≫ j).normalization ∧
    IsPullback (g ≫ j).toNormalization g (g ≫ j).fromNormalization j := by
  haveI : IsDominant (g ≫ j) :=
    ⟨(g ≫ j).isOpenMap.isOpen_range.dense (Set.range_nonempty (g ≫ j))⟩
  exact ⟨finite_normalization _ p,etale_on_charts _ (etale_sheet j a f g t ht p s ha),
    inferInstance,open_square j g⟩

end
end ConjectureE.BrauerGeometry.Ordered
