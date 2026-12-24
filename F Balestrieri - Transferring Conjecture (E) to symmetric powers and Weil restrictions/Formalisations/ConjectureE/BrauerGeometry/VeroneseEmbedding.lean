import ConjectureE.BrauerGeometry.VeroneseDisplay
import ConjectureE.BrauerGeometry.ImageProjective

/-! # Relative closed immersions given by spanning homogeneous systems -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.Gabber.Param.Veronese
open ProjectiveSpace Infinitesimal SheafLift SheafLift.RootTrace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {m d n : ℕ} {X Y Z : Scheme.{0}}
    {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]

variable {F : Fin (d+1) → MvPolynomial (Fin (m+1)) R}
open MvPolynomial

open BrauerGeometry.Image

namespace Family
variable (H : Family F n) (c : k →+* R)

/-- The projective morphism over Spec R associated with the polynomials F. -/
def embedding : overP (spec c) m ⟶ overP (spec c) d :=
  let E := H.realize (first (spec c) m) (second (spec c) m)
  pullback.lift (first (spec c) m) E.choose
    ((overP_square _ _).w.trans E.choose_spec.over.symm)

@[reassoc] theorem embedding_fst :
    H.embedding c ≫ first (spec c) d = first (spec c) m :=
  pullback.lift_fst ..

theorem embedding_displays :
    Displays F (first (spec c) m) (second (spec c) m)
      (H.embedding c ≫ second (spec c) d) := by
  let E := H.realize (first (spec c) m) (second (spec c) m)
  rw [show H.embedding c ≫ second (spec c) d = E.choose from pullback.lift_snd ..]
  exact E.choose_spec

theorem embedding_shows [IsLocalRing T] (x : space T ⟶ overP (spec c) m)
    {φ : R →+* T} {v : Fin (m+1) → T}
    (hφ : x ≫ first (spec c) m = spec φ) (hv : Shows (φ.comp c) v (x ≫ second (spec c) m)) :
    Shows (φ.comp c) (values F φ v) (x ≫ H.embedding c ≫ second (spec c) d) :=
  H.embedding_displays c _ x _ _ _ hφ hv

theorem normal [IsLocalRing T] (x : space T ⟶ overP (spec c) m)
    {φ : R →+* T} (hφ : x ≫ first (spec c) m = spec φ) :
    ∃ v, Normal (φ.comp c) v (x ≫ second (spec c) m) := by
  apply normal_over
  rw [Category.assoc,← (overP_square (spec c) m).w,← Category.assoc,hφ,spec_comp]

theorem embedding_mono : Mono (H.embedding c) := by
  constructor
  intro V x y h
  apply local_ext
  intro T _ _ u
  have he : x ≫ first (spec c) m = y ≫ first (spec c) m := by
    rw [← H.embedding_fst c,← Category.assoc,← Category.assoc,h]
  let φ := (Spec.preimage (u ≫ x ≫ first (spec c) m)).hom
  have hx : (u ≫ x) ≫ first (spec c) m = spec φ := by
    rw [Category.assoc]; exact (Spec.map_preimage _).symm
  have hy : (u ≫ y) ≫ first (spec c) m = spec φ := by
    rw [← hx,Category.assoc,Category.assoc,he]
  apply (overP_square (spec c) m).hom_ext (hx.trans hy.symm)
  obtain ⟨v,hv⟩ := normal c _ hx
  obtain ⟨w,hw⟩ := normal c _ hy
  have ha := H.embedding_shows c _ hx hv.shows
  have hb := H.embedding_shows c _ hy hw.shows
  rw [Category.assoc,← Category.assoc x,h,Category.assoc y,← Category.assoc u] at ha
  obtain ⟨s,hs⟩ := ha.scale hb
  obtain ⟨j,hj,-⟩ := show Normal _ w _ from hw
  exact hv.unique hw _ (H.recover φ hs hj)

instance embedding_closed : IsClosedImmersion (H.embedding c) := by
  haveI := ProjectiveSpace.proper k m
  haveI := ProjectiveSpace.proper k d
  haveI : IsProper (H.embedding c ≫ first (spec c) d) := by
    rw [H.embedding_fst c]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp (H.embedding c) (first (spec c) d),H.embedding_mono c⟩

end Family

end
end ConjectureE.Gabber.Param.Veronese
