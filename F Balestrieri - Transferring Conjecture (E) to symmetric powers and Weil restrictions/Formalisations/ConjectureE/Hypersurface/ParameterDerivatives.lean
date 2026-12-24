import ConjectureE.Hypersurface.MarkedSections

/-! # Smoothness calculations for affine families of hypersurfaces -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

variable {u : Y ⟶ X} {j : X ⟶ Proj (projGrading k n)}
    {p : X ⟶ Spec (.of R)} {F : MvPolynomial (Fin (n+1)) R}

open KaehlerDifferential

variable {ι : Type} [Fintype ι]

theorem polynomial_dimension (k : Type) [Field k] (ι : Type) [Fintype ι] :
    SmoothOfRelativeDimension (Fintype.card ι) (Monic.Parameters.ground ι k) := by
  let b := mvPolynomialBasis k ι
  haveI : Algebra.IsStandardSmooth k (MvPolynomial ι k) := by
    refine Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(mvPolynomialBasis_apply k ι i).symm⟩
  apply standard_map
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
    Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  rw [← b.mk_eq_rank'',Cardinal.mk_fintype]

def affineForm (a : A) (w : ι → A) : MvPolynomial ι A :=
  C a + ∑ i, MvPolynomial.X i * C (w i)

theorem affine_derivative (a : A) (w : ι → A) (i : ι) :
    pderiv i (affineForm a w) = C (w i) := by
  classical
  rw [affineForm,map_add,pderiv_C,zero_add,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_mul,pderiv_X_self,pderiv_C,mul_zero,one_mul,add_zero]
  · intro l _ hl
    rw [pderiv_mul,pderiv_X_of_ne hl,pderiv_C,mul_zero,zero_mul,add_zero]
  · simp

theorem jet_transverse (c : R →+* A) (z : Spec (.of A)) (x : A) (g : A →+* Dual A)
    (hg : (red A).comp g = RingHom.id A) (hb : g.comp c = (constJet A).comp c)
    (hx : (g x).snd ∉ z.asIdeal) : Transverse c x z := by
  letI := c.toAlgebra
  obtain ⟨δ,hδ⟩ := jet_derivation (R := R) g hg hb
  exact ⟨δ,by rw [hδ]; exact hx⟩

theorem affine_transverse (r : k →+* A) (a : A) (w : ι → A)
    (z : Spec (.of (MvPolynomial ι A))) (i : ι) (h : C (w i) ∉ z.asIdeal) :
    Transverse (C.comp r) (affineForm a w) z := by
  let P := MvPolynomial ι A
  let g := jet (RingHom.id P) (pderiv (R := A) i)
  apply jet_transverse _ _ _ g
  · exact jet_red _ _
  · apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · exact pderiv_C
  · change pderiv i (affineForm a w) ∉ _
    rwa [affine_derivative]

theorem extend_to_parameters (ι : Type) [Algebra k A] (δ : Derivation k A A)
    (z : Spec (.of (MvPolynomial ι A))) (a : A)
    (ha : C (δ a) ∉ z.asIdeal) : Transverse (C.comp (algebraMap k A)) (C a) z := by
  let P := MvPolynomial ι A
  let u := jet (C (σ := ι)) δ
  let g := eval₂Hom u (fun i : ι => constJet P (MvPolynomial.X i))
  have hg : (red P).comp g = RingHom.id P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply,eval₂Hom_X']
      rfl
  refine jet_transverse _ _ _ g hg ?_ ?_
  · apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · change TrivSqZeroExt.fst (g (C (algebraMap k A a))) = _
      rw [show g = _ from rfl,eval₂Hom_C]
      rfl
    · change TrivSqZeroExt.snd (g (C (algebraMap k A a))) = _
      rw [show g = _ from rfl,eval₂Hom_C]
      change C (δ (algebraMap k A a)) = 0
      rw [Derivation.map_algebraMap,map_zero]
  · rw [show g = _ from rfl,eval₂Hom_C]
    exact ha

theorem affine_transverse_fixed (r : k →+* A) (a : A) (w : ι → A)
    (z : Spec (.of (MvPolynomial ι A)))
    (ha : Transverse r a (sp (C (σ := ι)) z))
    (hw : ∀ i, w i ∈ (sp (C (σ := ι)) z).asIdeal ^ 2) :
    Transverse (C.comp r) (affineForm a w) z := by
  letI := r.toAlgebra
  obtain ⟨δ,hδ⟩ := ha
  rw [affineForm,add_comm]
  apply transverse_add
  · exact extend_to_parameters ι δ z a hδ
  · refine Ideal.sum_mem _ (fun i _ => (z.asIdeal^2).mul_mem_left _ ?_)
    let f := C (R := A) (σ := ι)
    have H := Ideal.mem_map_of_mem f (hw i)
    rw [Ideal.map_pow] at H
    exact pow_le_pow_left' (show (sp f z).asIdeal.map f ≤ z.asIdeal from
      Ideal.map_comap_le) 2 H

namespace MarkedSystem
variable {M : Set X} (B : MarkedSystem j M)

def form : Poly (MvPolynomial B.I k) :=
  MvPolynomial.map C B.fixed + ∑ i, C (MvPolynomial.X i) * MvPolynomial.map C (B.terms i)

def member (a : B.I → k) : Poly k :=
  MvPolynomial.map (MvPolynomial.eval a) B.form

theorem form_homogeneous : B.form.IsHomogeneous B.d := by
  refine (B.hom.map _).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
  simpa only [zero_add] using
    (isHomogeneous_C _ (MvPolynomial.X (R := k) i)).mul ((B.hom_terms i).map C)

theorem member_homogeneous (a : B.I → k) : (B.member a).IsHomogeneous B.d :=
  B.form_homogeneous.map _

theorem member_eq (a : B.I → k) : B.member a =
    B.fixed + ∑ i, C (a i) * B.terms i := by
  have H : (MvPolynomial.eval a).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C _
  simp only [member,form,map_add,map_sum,map_mul,map_C,eval_X,map_map,H,MvPolynomial.map_id]

theorem member_marked (a : B.I → k) : M ⊆ locus j (B.member a) := by
  intro x hx
  obtain ⟨D,hD⟩ := B.marked x hx
  rw [D.mem (B.member_homogeneous a) B.hd,B.member_eq,map_add,map_sum]
  refine D.z.asIdeal.add_mem hD.1 (Ideal.sum_mem _ (fun i _ => ?_))
  rw [map_mul]
  exact D.z.asIdeal.mul_mem_left _ (Ideal.pow_le_self (by decide : 2 ≠ 0) (B.double i x hx D))

theorem form_eval (r : k →+* A) (v : Fin (n+1) → A) :
    eval₂Hom (MvPolynomial.map r) (C ∘ v) B.form =
      affineForm (eval₂Hom r v B.fixed) (fun i => eval₂Hom r v (B.terms i)) := by
  have H (F : Poly k) :
      eval₂Hom (MvPolynomial.map r) ((C (σ := B.I)) ∘ v) (MvPolynomial.map C F) =
        C (eval₂Hom r v F) := by
    have e : (MvPolynomial.map (σ := B.I) r).comp C = C.comp r := Monic.Parameters.map_comp_C _ _
    rw [eval_map,eval_comp,e]
  simp only [form,map_add,map_sum,map_mul,H,eval₂Hom_C,map_X,affineForm]

end MarkedSystem

end
end ConjectureE.Hypersurface
