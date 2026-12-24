import ConjectureE.CurveMap.GenericEtaleAbove

/-! # Transport of the étale locus of a minimal normalization -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

attribute [local instance] open_dominant_map normalization_dominant affine_change

variable [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsIntegral T]

theorem degree_iso (i : X ⟶ Z) [IsIso i] [IsDominant i] : genericDegree i = 1 := by
  letI := (pull i).toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (pull_open_bijective i)

theorem genericDegree_of_iso (f : X ⟶ T) (g : Z ⟶ T) [IsDominant f] [IsDominant g]
    (i : X ⟶ Z) [IsIso i] (hi : i ≫ g = f) : genericDegree f = genericDegree g := by
  have he : genericDegree (i ≫ g) = genericDegree f := by congr 1
  rw [← he,genericDegree_mul,degree_iso i,mul_one]

theorem normalization_transport [CharZero k]
    (p : Y ⟶ Spec (.of k)) [Smooth p]
    (f : X ⟶ Y) (d : Z ⟶ Y) [IsAffineHom f] [Smooth f] [IsAffineHom d] [Smooth d]
    (l r : T ⟶ Y) [Smooth l] [Smooth r] [QuasiCompact l] [QuasiCompact r]
    [IsIntegral (pullback f l)] [IsIntegral (pullback d r)]
    (v : pullback f l ⟶ Z) (hv : v ≫ d = pullback.snd f l ≫ r)
    (hdeg : normalizationDegree f ≤ normalizationDegree d) :
    normalizationDegree f = normalizationDegree d ∧
      ∀ t : T, EtaleAbove f.fromNormalization (l t) ↔ EtaleAbove d.fromNormalization (r t) := by
  obtain ⟨i,_,hi⟩ := normalization_comparison p f d l r v hv hdeg
  constructor
  · haveI := finite_type_normalization f p
    haveI := finite_type_normalization d p
    rw [← normalizationDegree_change f l,← normalizationDegree_change d r]
    exact genericDegree_of_iso _ _ i hi
  intro t
  rw [← etale_above_change (normalization_square f l),
    ← etale_above_change (normalization_square d r)]
  exact etale_above_iso i hi _

end
end ConjectureE.CurveMap
