import ConjectureE.SymmetricModels.IncidenceCentre
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # The closure on a dominating model is a closed subscheme of the pulled back closure -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.BrauerGeometry.Incidence
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]
theorem image_dominant (f : X ⟶ Y) : IsSchemeTheoreticallyDominant f.toImage := by
  let a := f.toImage.imageι
  haveI : IsIso a := by
    refine IsClosedImmersion.isIso_of_ker_eq (a ≫ f.imageι) f.imageι a rfl ?_
    have h : a.ker = f.toImage.ker := Scheme.IdealSheafData.ker_subschemeι _
    rw [Scheme.Hom.ker_comp,h,Scheme.IdealSheafData.map_ker,Scheme.Hom.toImage_imageι,
      Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι]
  rw [isSchemeTheoreticallyDominant_iff,← Scheme.IdealSheafData.ker_subschemeι f.toImage.ker]
  exact Scheme.Hom.ker_eq_bot a

theorem image_lift (f : D ⟶ X) (h : D ⟶ Y) (r : X ⟶ Y) (e : f ≫ r = h) :
    ∃ c : f.image ⟶ h.image, c ≫ h.imageι = f.imageι ≫ r ∧ f.toImage ≫ c = h.toImage := by
  haveI := image_dominant f
  have he : h.imageι.ker ≤ (f.imageι ≫ r).ker := by
    rw [Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot (f.imageι ≫ r),← f.toImage.ker_eq_bot,
      Scheme.IdealSheafData.map_ker,Scheme.Hom.toImage_imageι_assoc,e]
  let c := IsClosedImmersion.lift h.imageι (f.imageι ≫ r) he
  have hc : c ≫ h.imageι = f.imageι ≫ r := IsClosedImmersion.lift_fac ..
  refine ⟨c,hc,?_⟩
  rw [← cancel_mono h.imageι,Category.assoc,hc,Scheme.Hom.toImage_imageι_assoc,
    Scheme.Hom.toImage_imageι,e]

theorem comparison (s : Y ⟶ S) (p : X ⟶ S) [IsSeparated p] (q : Q ⟶ S) (r : Y ⟶ Q) (hr : r ≫ q = s)
    (f : D ⟶ pullback s p) (h : D ⟶ pullback q p)
    (hl : f ≫ pullback.fst s p ≫ r = h ≫ pullback.fst q p)
    (he : f ≫ pullback.snd s p = h ≫ pullback.snd q p) :
    ∃ (c : f.image ⟶ h.image)
      (hc : c ≫ h.imageι ≫ pullback.fst q p = (f.imageι ≫ pullback.fst s p) ≫ r),
      IsClosedImmersion (pullback.lift c (f.imageι ≫ pullback.fst s p) hc) ∧
        f.toImage ≫ c = h.toImage := by
  subst s
  obtain ⟨c,hc,hd⟩ := image_lift f h (productMap q p r) (by
    apply pullback.hom_ext <;> simp only [Category.assoc,productMap_fst,productMap_snd,hl,he])
  have e : c ≫ h.imageι ≫ pullback.fst q p = (f.imageι ≫ pullback.fst (r ≫ q) p) ≫ r := by
    rw [← Category.assoc,hc,Category.assoc,productMap_fst,Category.assoc]
  refine ⟨c,e,?_,hd⟩
  let a := pullback.lift c (f.imageι ≫ pullback.fst (r ≫ q) p) e
  let d := pullback.fst (h.imageι ≫ pullback.fst q p) r
  let v := pullback.snd (h.imageι ≫ pullback.fst q p) r
  let l := pullback.lift (f := r ≫ q) (g := p) v (d ≫ h.imageι ≫ pullback.snd q p) (by
    rw [← Category.assoc,← pullback.condition]
    simp only [Category.assoc,d]
    rw [pullback.condition])
  have eq : a ≫ l = f.imageι := by
    apply pullback.hom_ext
    · simp only [a,l,v,Category.assoc,pullback.lift_fst,pullback.lift_snd]
    · simp only [a,l,d,Category.assoc,pullback.lift_snd,pullback.lift_fst_assoc]
      rw [← Category.assoc,hc,Category.assoc,productMap_snd]
  haveI : IsClosedImmersion (a ≫ l) := by rw [eq]; infer_instance
  haveI : IsSeparated (l ≫ pullback.fst (r ≫ q) p) := by
    unfold l
    rw [pullback.lift_fst]
    infer_instance
  haveI := IsSeparated.of_comp l (pullback.fst (r ≫ q) p)
  exact IsClosedImmersion.of_comp a l
end
end ConjectureE.BrauerGeometry.Incidence
