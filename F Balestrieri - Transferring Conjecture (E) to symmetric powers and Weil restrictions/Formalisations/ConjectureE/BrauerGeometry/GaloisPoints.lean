import ConjectureE.BrauerGeometry.GaloisDescent

/-! # The absolute Veronese embedding and its field-valued image -/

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

namespace Family

variable (H : Family G n)

def absolute : P L m ⟶ P L d :=
  (H.realize (projectiveStructure L m) (𝟙 _)).choose

theorem absolute_over : H.absolute ≫ projectiveStructure L d = projectiveStructure L m := by
  have E := (H.realize (projectiveStructure L m) (𝟙 _)).choose_spec.over
  rwa [Category.id_comp] at E

theorem absolute_shows (x : space K ⟶ P L m) {φ : L →+* K} {v : Fin (m+1) → K}
    (h : Shows φ v x) : Shows φ (values G φ v) (x ≫ H.absolute) :=
  (H.realize (projectiveStructure L m) (𝟙 _)).choose_spec K x φ φ v h.over
    (by rwa [Category.comp_id])

instance absolute_closed : IsClosedImmersion H.absolute := by
  haveI := ProjectiveSpace.proper L m
  haveI := ProjectiveSpace.proper L d
  haveI : IsProper (H.absolute ≫ projectiveStructure L d) := by
    rw [H.absolute_over]; infer_instance
  refine (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp H.absolute (projectiveStructure L d),?_⟩
  constructor
  intro V x y h
  apply local_ext
  intro T _ _ u
  obtain ⟨φ,v,hv⟩ := normal_exists (u ≫ x)
  obtain ⟨w,hw⟩ := normal_over (q := u ≫ y) (c := φ) (by
    rw [← hv.over,Category.assoc,Category.assoc,← H.absolute_over,← Category.assoc y,
      ← Category.assoc x,h])
  have E := (H.realize (projectiveStructure L m) (𝟙 _)).choose_spec
  change Displays G _ _ H.absolute at E
  have ha := E T (u ≫ x) φ φ v hv.over (by rw [Category.comp_id]; exact hv.shows)
  have hb := E T (u ≫ y) φ φ w hw.over (by rw [Category.comp_id]; exact hw.shows)
  rw [Category.assoc,h,← Category.assoc] at ha
  obtain ⟨s,hs⟩ := ha.scale hb
  obtain ⟨j,hj,-⟩ := show Normal _ w _ from hw
  exact hv.unique hw _ (H.recover φ hs hj)

theorem absolute_image {φ : L →+* K} {v : Fin (d+1) → K} {z : space K ⟶ P L d}
    (hv : Shows φ v z) :
    (∃ x, x ≫ H.absolute = z) ↔ ImageVector G φ v := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,hw⟩ := normal_over (q := x) (c := φ) (by
      rw [← hv.over,Category.assoc,H.absolute_over])
    obtain ⟨u,hu⟩ := (H.absolute_shows x hw.shows).scale hv
    refine ⟨w,?_,u,funext hu⟩
    obtain ⟨j,hj,-⟩ := hw
    intro h
    exact zero_ne_one (α := K) (by simpa only [h,Pi.zero_apply] using hj)
  rintro ⟨w,hw,u,rfl⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨x,hx⟩ := shows_exists φ j (isUnit_iff_ne_zero.mpr hj)
  exact ⟨x,((H.absolute_shows x hx).scaled u (w := u.val • values G φ w)
    (fun _ => rfl)).unique hv⟩

end Family

end
end ConjectureE.Gabber.Param.Veronese
