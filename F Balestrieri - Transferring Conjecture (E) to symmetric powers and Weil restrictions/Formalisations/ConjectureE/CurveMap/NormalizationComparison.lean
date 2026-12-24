import ConjectureE.CurveMap.NormalizationConnected

/-! # Comparing relative normalizations after smooth base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

theorem open_dominant_map [Nonempty X] [IrreducibleSpace Y] (f : X ⟶ Y)
    [UniversallyOpen f] : IsDominant f :=
  ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty f)⟩

theorem normalization_dominant (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsDominant f] : IsDominant f.fromNormalization := by
  haveI : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  exact IsDominant.of_comp f.toNormalization f.fromNormalization

theorem normalization_square (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (l : T ⟶ Y) [Smooth l] :
    IsPullback (f.normalizationPullback l ≫ pullback.fst f.fromNormalization l)
      (pullback.snd f l).fromNormalization f.fromNormalization l := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (f.normalizationPullback l)) rfl
    (f.normalizationPullback_snd l)
  rw [Category.assoc,pullback.condition,← Category.assoc,Scheme.Hom.normalizationPullback_snd]

theorem finite_comparison [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsFinite f] [IsFinite g] [IsDominant f] [IsDominant g]
    (hy : NormalStalks Y) (i : X ⟶ Y) (hi : i ≫ g = f) (h : genericDegree f ≤ genericDegree g) :
    IsIso i := by
  haveI : IsDominant (i ≫ g) := by rw [hi]; infer_instance
  haveI : IsFinite (i ≫ g) := by rw [hi]; infer_instance
  haveI := dominant_left i g
  haveI := IsFinite.of_comp i g
  apply iso_of_genericDegree_one i hy
  have e : genericDegree (i ≫ g) = genericDegree f := by congr 1
  have le : genericDegree i ≤ 1 := Nat.le_of_mul_le_mul_left
    (by rw [← genericDegree_mul,e,mul_one]; exact h) (genericDegree_pos g)
  exact le.antisymm (genericDegree_pos i)

variable [IsIntegral X] [IsIntegral Y] [IsIntegral T]
attribute [local instance] open_dominant_map normalization_dominant

def normalizationDegree (f : X ⟶ Y) [IsAffineHom f] [Smooth f] : ℕ :=
  genericDegree f.fromNormalization

theorem normalizationDegree_change (f : X ⟶ Y) [IsAffineHom f] [Smooth f]
    [IsFinite f.fromNormalization] (l : T ⟶ Y) [Smooth l] [IsIntegral (pullback f l)]
    [IsAffineHom (pullback.snd f l)] :
    normalizationDegree (pullback.snd f l) = normalizationDegree f :=
  genericDegree_base_change _ _ _ _ (normalization_square f l)

omit [IsIntegral X] [IsIntegral Y] [IsIntegral T] in
theorem affine_change (f : X ⟶ Y) [IsAffineHom f] (l : T ⟶ Y) :
    IsAffineHom (pullback.snd f l) :=
  MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹IsAffineHom f›

attribute [local instance] affine_change

/-- A map on the original smooth spaces induces a comparison of the
two finite covers over the same base. Minimality of the first degree
forces that comparison to be an isomorphism. -/
theorem normalization_comparison [IsIntegral Z] [CharZero k]
    (p : Y ⟶ Spec (.of k)) [Smooth p]
    (f : X ⟶ Y) (d : Z ⟶ Y) [IsAffineHom f] [Smooth f] [IsAffineHom d] [Smooth d]
    (l r : T ⟶ Y) [Smooth l] [Smooth r] [IsIntegral (pullback f l)]
    [IsIntegral (pullback d r)]
    (v : pullback f l ⟶ Z) (hv : v ≫ d = pullback.snd f l ≫ r)
    (hdeg : normalizationDegree f ≤ normalizationDegree d) :
    ∃ i : (pullback.snd f l).normalization ⟶ (pullback.snd d r).normalization,
      IsIso i ∧ i ≫ (pullback.snd d r).fromNormalization =
        (pullback.snd f l).fromNormalization := by
  let a := pullback.snd f l
  let b := pullback.snd d r
  let u := pullback.lift v a hv
  have he : a = (u ≫ b.toNormalization) ≫ b.fromNormalization := by
    rw [Category.assoc,Scheme.Hom.toNormalization_fromNormalization]
    exact (pullback.lift_snd ..).symm
  let i := a.normalizationDesc _ _ he
  have hi : i ≫ b.fromNormalization = a.fromNormalization :=
    a.normalizationDesc_comp ..
  haveI := finite_type_normalization f p
  haveI := finite_type_normalization d p
  haveI := finite_type_normalization a (l ≫ p)
  haveI := finite_type_normalization b (r ≫ p)
  refine ⟨i,finite_comparison _ _ ((normal_smooth (b ≫ r ≫ p)).normalization b) i hi ?_,hi⟩
  change normalizationDegree a ≤ normalizationDegree b
  rw [normalizationDegree_change f l,normalizationDegree_change d r]
  exact hdeg

end
end ConjectureE.CurveMap
