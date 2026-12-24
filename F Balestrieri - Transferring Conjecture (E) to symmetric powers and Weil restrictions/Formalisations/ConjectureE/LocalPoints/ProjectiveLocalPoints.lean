import ConjectureE.Hypersurface.MovingCurves
import ConjectureE.LocalPoints.AffineCurvePoints
import ConjectureE.LocalPoints.CompletionSections

/-! # Reduction of local solubility over ℚ to affine curves -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Filter
open scoped TensorProduct
namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open ZeroCycle SmoothDimension Hypersurface
variable {X Y : Scheme.{0}} {A : CommRingCat.{0}}

/-- A nonempty affine chart remains integral over any extension of the field. -/
theorem tensor_domain {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    (p : X ⟶ Spec (.of k)) [GeometricallyIntegral p] (j : Spec A ⟶ X)
    [IsOpenImmersion j] [Nonempty (Spec A)] [Algebra k A]
    (he : j ≫ p = toBase k A) : IsDomain (K ⊗[k] A) := by
  let t := toBase k K
  let i := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom)
  have hc : IsPullback i (toBase K (K ⊗[k] A)) (j ≫ p) t := by
    rw [he]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct k K A)).flip
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) K t
  haveI : IsOpenImmersion (ConnectedSections.overMap j p t) :=
    MorphismProperty.of_isPullback (ConnectedSections.over_square j p t)
      (inferInstanceAs (IsOpenImmersion j))
  obtain ⟨x⟩ := ‹Nonempty (Spec A)›
  obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback hc x (IsLocalRing.closedPoint K)
    (Subsingleton.elim _ _)
  haveI : Nonempty (Spec (.of (K ⊗[k] A))) := ⟨z⟩
  apply (affine_isIntegral_iff (.of (K ⊗[k] A))).mp
  exact isIntegral_of_isOpenImmersion (hc.isoPullback.hom ≫ ConnectedSections.overMap j p t)

theorem low_dimension (p : X ⟶ Spec (.of ℚ)) [GeometricallyIntegral p] [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X ≤ 1) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime], Nonempty (Spec (.of ℚ_[l]) ⟶ X) := by
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨B,i,hi,y,_⟩ := Scheme.exists_Spec_apply_eq x
  haveI : Nonempty (Spec B) := ⟨y⟩
  haveI : IsDomain B := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion i)
  letI : Algebra ℚ B := (Spec.preimage (i ≫ p)).hom.toAlgebra
  have e : i ≫ p = toBase ℚ B := (Spec.map_preimage (i ≫ p)).symm
  haveI : Algebra.FiniteType ℚ B := by
    apply RingHom.finiteType_algebraMap.mp
    change (Spec.preimage (i ≫ p)).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := Spec.preimage (i ≫ p))).mp
    rw [Spec.map_preimage]
    infer_instance
  haveI := tensor_domain (AlgebraicClosure ℚ) p i e
  have dim : ringKrullDim B ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (IsInducing.topologicalKrullDim_le i.isOpenEmbedding.isInducing).trans hd
  filter_upwards [affine_curve B dim] with l hl
  intro inst
  obtain ⟨f⟩ := hl
  exact ⟨Spec.map (CommRingCat.ofHom f) ≫ i⟩

/-- Cut a positive-dimensional variety down to a geometrically integral
curve. The zero-dimensional case already has the required dimension. -/
theorem projective (p : X ⟶ Spec (.of ℚ)) (h : Variety p) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime], Nonempty (Spec (.of ℚ_[l]) ⟶ X) := by
  haveI := h.smooth
  haveI := h.geometricallyIntegral
  haveI := h.proper p
  haveI := h.integral p
  obtain ⟨m,hm⟩ := global_dimension p
  by_cases hm' : m = 0
  · apply low_dimension p
    rw [field_dimension (n := m) p,hm']
    simp
  haveI : SmoothOfRelativeDimension (1+(m-1)) p := by
    rw [show 1+(m-1) = m by omega]; exact hm
  obtain ⟨n,j,hj,he⟩ := h.projective
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isOpen_univ.isLocallyClosed
  have hc : ∀ a ∈ ({x} : Set X), IsClosed {a} := by
    rintro a (rfl : a = x)
    exact hx
  obtain ⟨D,i,hi,_,hs,hg,_⟩ :=
    complete_intersection he (Set.finite_singleton _) hc (Set.singleton_nonempty _) (m-1) 1 le_rfl
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (i ≫ p)
  have dim : topologicalKrullDim D ≤ 1 := by rw [field_dimension (n := 1) (i ≫ p)]; simp
  filter_upwards [low_dimension (i ≫ p) dim] with l hl
  intro inst
  obtain ⟨u⟩ := hl
  exact ⟨u ≫ i⟩

open NumberField Adelic

def residuePrime (u : FinitePlace ℚ) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv u.maximalIdeal).val

theorem residuePrime_injective : Function.Injective residuePrime := by
  intro u v e
  exact FinitePlace.maximalIdeal_injective
    (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext e))

theorem padic_point (p : X ⟶ Spec (.of ℚ)) (u : FinitePlace ℚ)
    (h : ∀ [Fact (residuePrime u).Prime], Nonempty (Spec (.of ℚ_[residuePrime u]) ⟶ X)) :
    Nonempty (PointAt p (.finite u)) := by
  haveI : Fact (residuePrime u).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv u.maximalIdeal).property⟩
  obtain ⟨f⟩ := h
  let v := Place.finite u
  letI : Algebra ℚ v.FieldAt := Place.algebraAt v
  let g : ℚ_[residuePrime u] →+* v.FieldAt :=
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv u.maximalIdeal).symm.toRingEquiv.toRingHom
  let x := Spec.map (CommRingCat.ofHom g) ≫ f
  have hx : x ≫ p = toBase ℚ v.FieldAt := by
    rw [← Spec.map_preimage (x ≫ p)]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _))
  exact ⟨liftPoint p x hx,pullback.lift_snd _ _ _⟩

/-- Smooth projective geometrically integral varieties over ℚ have
points at all but finitely many places. -/
theorem almost_everywhere (p : X ⟶ Spec (.of ℚ)) (h : Variety p) :
    ∃ B : Set (Place ℚ), B.Finite ∧ ∀ v ∉ B, Nonempty (PointAt p v) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (projective p h)
  let a := fun u : InfinitePlace ℚ => Place.real u (ArchPlaces.rational_real u)
  have hs := (Set.finite_Iio n).preimage residuePrime_injective.injOn
  refine ⟨_,(hs.image Place.finite).union (Set.finite_range a),?_⟩
  intro v hv
  cases v with
  | finite u =>
    exact padic_point p u (hn _ (le_of_not_gt fun hu => hv (.inl ⟨u,hu,rfl⟩)))
  | real u hu => exact (hv (.inr ⟨u,rfl⟩)).elim
  | complex u hu =>
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr hu (ArchPlaces.rational_real u)).elim

end
end ConjectureE.LocalPoints
