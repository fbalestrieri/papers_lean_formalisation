import ConjectureEGeometry.WeilAffine
import Mathlib.RingTheory.FinitePresentation

/-! # Finite presentation of the affine Weil restriction

Only the coordinates of a finite generating set of the defining ideal are
needed. Modulo these coordinates the generic substitution already kills the
entire ideal.
-/
open scoped TensorProduct
namespace ConjectureEGeometry.WeilAffine
noncomputable section
universe u

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι k K)
  {σ : Type u} (I : Ideal (MvPolynomial σ K))

theorem equations_fg (hI : I.FG) : (equations b I).FG := by
  classical
  obtain ⟨s, hs⟩ := hI
  let c (f : MvPolynomial σ K) (i : ι) := coeff b (generic b f) i
  let S := s.biUnion fun f => Finset.univ.image (c f)
  let J := Ideal.span (S : Set (MvPolynomial (σ × ι) k))
  have mem (f) (hf : f ∈ s) (i : ι) : c f i ∈ J := Ideal.subset_span (Finset.mem_biUnion.mpr
    ⟨f, hf, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let q := Ideal.Quotient.mkₐ k J
  let sub := (changeAlgebra (K := K) q).comp (generic b)
  have kill : I ≤ RingHom.ker sub.toRingHom := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro f hf
    apply coeff_ext b
    intro i
    change coeff b (changeAlgebra q (generic b f)) i = _
    rw [coeff_changeAlgebra]
    change Ideal.Quotient.mk J (c f i) = _
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (mem f hf i), coeff]
  refine ⟨S, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro z hz
    obtain ⟨f,hf,i,hi⟩ : ∃ f ∈ s, ∃ i, c f i = z := by
      obtain ⟨f,hf,hi⟩ := Finset.mem_biUnion.mp (show z ∈ S from hz)
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hi
      exact ⟨f,hf,i,hi⟩
    exact Ideal.subset_span ⟨f, hs ▸ Ideal.subset_span hf, i, hi.symm⟩
  · apply Ideal.span_le.mpr
    rintro z ⟨f,hf,i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (coeff b (generic b f) i) = 0
    rw [← coeff_changeAlgebra]
    change coeff b (sub f) i = 0
    simp [show sub f = 0 from kill hf, coeff]

/-- Changing the chosen polynomial presentation preserves the representing algebra. -/
def presentation_equiv (A : Type u) [CommRing A] [Algebra K A]
    (e : (MvPolynomial σ K ⧸ I) ≃ₐ[K] A) : representingAlgebra b I ≃ₐ[k] affineRing b A := by
  let W := affineRing b A
  let B := representingAlgebra b I
  let u := affinePoints b A (AlgHom.id k W)
  let v := points b I (AlgHom.id k B)
  let f : B →ₐ[k] W := (points b I).symm (u.comp e.toAlgHom)
  let g : W →ₐ[k] B := (affinePoints b A).symm (v.comp e.symm.toAlgHom)
  have f_eval : (changeAlgebra f).comp v = u.comp e.toAlgHom := by
    rw [← points_natural]
    exact (points b I).apply_symm_apply _
  have g_eval : (changeAlgebra g).comp u = v.comp e.symm.toAlgHom := by
    rw [← affinePoints_natural]
    exact (affinePoints b A).apply_symm_apply _
  apply AlgEquiv.ofAlgHom f g
  · apply (affinePoints b A).injective
    rw [affinePoints_natural, show affinePoints b A g = _ from (affinePoints b A).apply_symm_apply _]
    exact AlgHom.ext (fun x => (DFunLike.congr_fun f_eval (e.symm x)).trans (congrArg u (e.apply_symm_apply x)))
  · apply (points b I).injective
    rw [points_natural, show points b I f = _ from (points b I).apply_symm_apply _]
    exact AlgHom.ext (fun x => (DFunLike.congr_fun g_eval (e x)).trans (congrArg v (e.symm_apply_apply x)))

/-- Finite presentation descends across Weil restriction along any finite free algebra. -/
instance finitePresentation_affineRing (A : Type u) [CommRing A] [Algebra K A]
    [Algebra.FinitePresentation K A] : Algebra.FinitePresentation k (affineRing b A) := by
  obtain ⟨(σ : Type u),_,π,surj,hker⟩ :=
    Algebra.FinitePresentation.iff_quotient_mvPolynomial'.mp (inferInstance : Algebra.FinitePresentation K A)
  let I := RingHom.ker π.toRingHom
  let e : (MvPolynomial σ K ⧸ I) ≃ₐ[K] A := Ideal.quotientKerAlgEquivOfSurjective surj
  haveI : Algebra.FinitePresentation k (representingAlgebra b I) :=
    Algebra.FinitePresentation.quotient (equations_fg b I hker)
  exact Algebra.FinitePresentation.equiv (presentation_equiv b I A e)

end
end ConjectureEGeometry.WeilAffine
