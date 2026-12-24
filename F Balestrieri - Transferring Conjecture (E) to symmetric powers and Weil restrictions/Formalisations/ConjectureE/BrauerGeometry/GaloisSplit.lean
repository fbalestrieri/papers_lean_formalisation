import ConjectureE.BrauerGeometry.GaloisPoints

/-! # Agreement of the descended projective image with a specialized chart -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct
open ProjectiveSpace Infinitesimal SheafLift SheafLift.RootTrace BrauerGeometry.Image
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k R : Type} [Field k] [CommRing R]
    {M : Fin (d+1) → MvPolynomial (Fin (m+1)) R}
    {D : Fin (d+1) → MvPolynomial (Fin (m+1)) F}

namespace Family
variable (H : Family M n) (c : k →+* R)

theorem relative_image (f : R →+* L) (φ : L →+* K)
    {v : Fin (d+1) → K} {z : space K ⟶ P k d}
    (hv : Shows ((φ.comp f).comp c) v z) :
    (∃ x : space K ⟶ overP (spec c) m, x ≫ first (spec c) m = spec (φ.comp f) ∧
        x ≫ H.embedding c ≫ second (spec c) d = z) ↔
      ImageVector (mapped M f) φ v := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := normal c _ hx
    obtain ⟨u,hu⟩ := (H.embedding_shows c x hx hw.shows).scale hv
    refine ⟨w,?_,u,?_⟩
    · obtain ⟨j,hj,-⟩ := hw
      intro h
      exact zero_ne_one (α := K) (by simpa only [h,Pi.zero_apply] using hj)
    rw [values_mapped]
    exact funext hu
  rintro ⟨w,hw,u,rfl⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨x,hx⟩ := shows_exists ((φ.comp f).comp c) j (isUnit_iff_ne_zero.mpr hj)
  have he : spec (φ.comp f) ≫ spec c = x ≫ projectiveStructure k m := by
    rw [hx.over,spec_comp]
  let a := pullback.lift _ _ he
  have ha : a ≫ first (spec c) m = spec (φ.comp f) := pullback.lift_fst ..
  have hb : a ≫ second (spec c) m = x := pullback.lift_snd ..
  refine ⟨a,ha,?_⟩
  have hg := H.embedding_shows c a ha (v := w) (by rwa [hb])
  rw [values_mapped] at hv
  exact (hg.scaled u (w := u.val • values M (φ.comp f) w) (fun _ => rfl)).unique hv

/-- The descended embedding has precisely the geometric image of
the Veronese chart over a chosen lift of the point. -/
theorem split_image (f : R →+* L) (A : Family D n)
    (h : ∀ (T : Type) [Field T] (φ : L →+* T) (v : Fin (d+1) → T),
      ImageVector (mapped M f) φ v ↔ ImageVector D (φ.comp (algebraMap F L)) v)
    (b : space F ⟶ space k) (hb : spec f ≫ spec c = spec (algebraMap F L) ≫ b)
    (a : space K ⟶ space L)
    (z : space K ⟶ P F d)
    (hz : z ≫ projectiveStructure F d = a ≫ spec (algebraMap F L)) :
    (∃ w, w ≫ A.absolute = z) ↔
      ∃ x : space K ⟶ overP (spec c) m, x ≫ first (spec c) m = a ≫ spec f ∧
        x ≫ H.embedding c ≫ second (spec c) d = z ≫ reduceScalars b d := by
  let φ := (Spec.preimage a).hom
  have ha : spec φ = a := Spec.map_preimage _
  rw [← ha,spec_comp] at hz ⊢
  obtain ⟨v,hv⟩ := normal_over hz
  have hs : Shows ((φ.comp f).comp c) v (z ≫ reduceScalars b d) := by
    obtain ⟨i,hi,rfl⟩ := hv
    refine Normal.shows ⟨i,hi,reduceScalars_affinePoint b d _ _ ?_ _ i hi⟩
    change spec (φ.comp (algebraMap F L)) ≫ b = spec ((φ.comp f).comp c)
    rw [← spec_comp,← spec_comp,← spec_comp,Category.assoc,Category.assoc,hb]
  rw [A.absolute_image hv.shows,H.relative_image c f φ hs]
  exact (h K φ v).symm

end Family

end
end ConjectureE.Gabber.Param.Veronese
