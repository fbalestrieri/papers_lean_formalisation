import ConjectureE.ConnectedSections.GeometricSections

/-! # Relative dimension on smooth affine charts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.SmoothDimension
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {m n : ℕ} {X Y S : Scheme.{0}}

theorem source_local (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (p : X ⟶ S) (h : ∀ x : X, ∃ (V : Scheme.{0}) (i : V ⟶ X),
      IsOpenImmersion i ∧ x ∈ Set.range i ∧ P (i ≫ p)) : P p := by
  choose V i hi hx hp using h
  let U : X.OpenCover := {
    I₀ := X
    X := V
    f := i
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x,hx x⟩,hi⟩ }
  exact (IsZariskiLocalAtSource.iff_of_openCover U).mpr hp

theorem standard_rank [Nontrivial A] {f : R →+* A}
    (h : f.IsStandardSmoothOfRelativeDimension n)
    (h' : f.IsStandardSmoothOfRelativeDimension m) : n = m := by
  letI := f.toAlgebra
  haveI := h.toAlgebra
  haveI := h'.toAlgebra
  exact Nat.cast_injective
    ((Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R)
      (S := A) n).symm.trans
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential m))

theorem standard_dimension {f : R →+* A} (h : f.IsStandardSmooth) :
    ∃ n : ℕ, f.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨_,_,_,_,⟨P⟩⟩ := h
  letI := f.toAlgebra
  exact ⟨_,_,_,_,‹_›,P,rfl⟩

theorem standard_map (f : R →+* A) (hf : f.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom f)) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hf

theorem refined_spec
    {P : ∀ {R A : Type} [CommRing R] [CommRing A], (R →+* A) → Prop}
    {f : R →+* A} (hf : RingHom.Locally P f) (x : Spec (.of A)) :
    ∃ a : A, x ∈ Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization.Away a)))) ∧
        P ((algebraMap A (Localization.Away a)).comp f) := by
  obtain ⟨s,hs,h⟩ := hf
  obtain ⟨a,ha,na⟩ : ∃ a ∈ s, a ∉ x.asIdeal := by
    by_contra! h
    apply x.2.ne_top
    rw [← top_le_iff,← hs,Ideal.span_le]
    exact h
  refine ⟨a,?_,h _ ha⟩
  have H := PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
  exact (eq_iff_iff.mp congr(x ∈ $H)).mpr na

theorem chart_dimension (p : X ⟶ Spec (.of R)) [Smooth p] (x : X) :
    ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ X) (f : R →+* A) (n : ℕ),
      IsOpenImmersion i ∧ x ∈ Set.range i ∧ i ≫ p = Spec.map (CommRingCat.ofHom f) ∧
      f.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨A,i,hi,y,rfl⟩ := Scheme.exists_Spec_apply_eq x
  let f := (Spec.preimage (i ≫ p)).hom
  have he : Spec.map (CommRingCat.ofHom f) = i ≫ p := Spec.map_preimage _
  have H : f.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom f)).mp (by rw [he]; infer_instance)
  obtain ⟨a,⟨z,hz⟩,h⟩ := refined_spec H.locally_isStandardSmooth y
  obtain ⟨n,hs⟩ := standard_dimension h
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  refine ⟨_,j ≫ i,_,n,inferInstance,⟨z,congrArg i hz⟩,?_,hs⟩
  rw [Category.assoc,← he,← Spec.map_comp]
  rfl

theorem spec_dimension {f : R →+* A} (x : Spec (.of A))
    (hf : f.IsStandardSmoothOfRelativeDimension n)
    (h : SmoothOfRelativeDimension m (Spec.map (CommRingCat.ofHom f))) : n = m := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)] at h
  obtain ⟨a,⟨y,_⟩,ha⟩ := refined_spec h x
  haveI : Nontrivial (Localization.Away a) := PrimeSpectrum.nontrivial y
  have H := (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Localization.Away a) a).comp hf
  rw [zero_add] at H
  exact standard_rank H ha

theorem dimension_unique (p : X ⟶ Spec (.of R)) (x : X)
    (h : SmoothOfRelativeDimension n p) (h' : SmoothOfRelativeDimension m p) : n = m := by
  haveI := SmoothOfRelativeDimension.smooth n p
  obtain ⟨A,i,f,r,hi,⟨y,_⟩,he,hf⟩ := chart_dimension p x
  have hn := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension n) h i
  have hm := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) h' i
  rw [he] at hn hm
  exact (spec_dimension y hf hn).symm.trans (spec_dimension y hf hm)

theorem local_dimension (p : X ⟶ Spec (.of R)) [Smooth p] (x : X) :
    ∃ (V : Scheme.{0}) (i : V ⟶ X) (n : ℕ), IsOpenImmersion i ∧ x ∈ Set.range i ∧
      SmoothOfRelativeDimension n (i ≫ p) := by
  obtain ⟨A,i,f,r,hi,hy,he,hf⟩ := chart_dimension p x
  exact ⟨_,i,r,hi,hy,he.symm ▸ standard_map f hf⟩

theorem global_dimension [IrreducibleSpace X] (p : X ⟶ Spec (.of R)) [Smooth p] :
    ∃ n, SmoothOfRelativeDimension n p := by
  obtain ⟨x⟩ := ‹IrreducibleSpace X›.toNonempty
  obtain ⟨U,i,n,hi,hx,hn⟩ := local_dimension p x
  refine ⟨n,source_local (@SmoothOfRelativeDimension n) p ?_⟩
  intro y
  obtain ⟨V,j,m,hj,hy,hm⟩ := local_dimension p y
  obtain ⟨z,_,⟨a,ha⟩,⟨b,hb⟩⟩ := ((irreducibleSpace_def X).mp inferInstance).2
    (Set.range i) (Set.range j) i.isOpenEmbedding.isOpen_range j.isOpenEmbedding.isOpen_range
    ⟨x,Set.mem_univ _,hx⟩ ⟨y,Set.mem_univ _,hy⟩
  obtain ⟨w,_,_⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback i j)
    a b (ha.trans hb.symm)
  have hn' := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension n) hn (pullback.fst i j)
  have hm' := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) hm (pullback.snd i j)
  rw [← Category.assoc,pullback.condition,Category.assoc] at hn'
  exact ⟨_,j,hj,hy,(dimension_unique _ w hn' hm').symm ▸ hm⟩

theorem standard_chart (p : X ⟶ Spec (.of R)) [hp : SmoothOfRelativeDimension n p] (x : X) :
    ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ X) (f : R →+* A),
      IsOpenImmersion i ∧ x ∈ Set.range i ∧ i ≫ p = Spec.map (CommRingCat.ofHom f) ∧
      f.IsStandardSmoothOfRelativeDimension n := by
  haveI := SmoothOfRelativeDimension.smooth n p
  obtain ⟨A,i,f,r,hi,⟨y,h⟩,he,hf⟩ := chart_dimension p x
  have hn := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension n)
    hp i
  rw [he] at hn
  exact ⟨_,i,f,hi,⟨y,h⟩,he,(spec_dimension y hf hn) ▸ hf⟩

end
end ConjectureE.SmoothDimension
