import ConjectureE.CurveMap.OneCoordinateAgreement

/-! # Agreement on arbitrary pointed standard smooth charts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Implicit.Deformation
open scoped Classical
variable {k : Type} [Field k] {U Y : Scheme.{0}}

namespace Plane
open Infinitesimal

open SheafLift

open MvPolynomial
variable {σ A R F : Type} [CommRing A] [CommRing R] [CommRing F]
    [Algebra (MvPolynomial σ k) A] {X : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (m : ℕ)
    (j : space A ⟶ X) [Mono j]
    (hj : j ≫ p = spec (algebraMap (MvPolynomial σ k) A) ≫ spec C)
    (P : StandardEtalePresentation (MvPolynomial σ k) A)

variable (a c : A →+* R) (e : R →+* F) (he : e.comp a = e.comp c)
    (hc : (a.comp (proj σ k A)).comp C = (c.comp (proj σ k A)).comp C)

include P in
theorem intermediate_lift (φ : MvPolynomial σ k →+* R)
    (h : e.comp φ = (e.comp a).comp (proj σ k A)) :
    ∃ (T : Type) (_ : CommRing T) (l : R →+* T) (y : A →+* T) (r : T →+* F),
      Etale (spec l) ∧ r.comp l = e ∧ r.comp y = e.comp a ∧
        y.comp (proj σ k A) = l.comp φ := by
  let B := MvPolynomial σ k
  letI : Algebra B R := φ.toAlgebra
  let T := TensorProduct B R A
  let l := algebraMap R T
  let y := (Algebra.TensorProduct.includeRight : A →ₐ[B] T).toRingHom
  have sq : IsPullback (spec l) (spec y) (spec φ) (spec (proj σ k A)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B R A)
  have he : spec e ≫ spec φ = spec (e.comp a) ≫ spec (proj σ k A) := by
    rw [spec_comp,spec_comp,h]
  let r := (Spec.preimage (sq.lift _ _ he)).hom
  have hr : spec r = sq.lift _ _ he := Spec.map_preimage _
  refine ⟨T,_,l,y,r,MorphismProperty.of_isPullback (P := @Etale) sq.flip (projection_etale P),?_,?_,?_⟩
  · have H : spec (r.comp l) = spec e := by rw [← spec_comp,hr,sq.lift_fst]
    exact CommRingCat.hom_ext_iff.mp (Spec.map_injective H)
  · have H : spec (r.comp y) = spec (e.comp a) := by rw [← spec_comp,hr,sq.lift_snd]
    exact CommRingCat.hom_ext_iff.mp (Spec.map_injective H)
  have H := sq.w.symm
  rw [spec_comp,spec_comp] at H
  exact CommRingCat.hom_ext_iff.mp (Spec.map_injective H)

include hj P he hc in
theorem coordinates [CharZero k] [IsLocalRing F] [CharZero (IsLocalRing.ResidueField F)] (I : Finset σ)
    (hi : ∀ l : σ, l ∉ I → a (proj σ k A (MvPolynomial.X l)) = c (proj σ k A (MvPolynomial.X l))) :
    Near p (m+1) (spec e) (spec a ≫ j) (spec c ≫ j) := by
  induction I using Finset.induction_on generalizing R with
  | empty =>
    apply no_coordinate p m j P a c e he
    apply MvPolynomial.ringHom_ext
    · exact DFunLike.congr_fun hc
    exact fun l => hi l (Finset.notMem_empty l)
  | @insert i I _ ih =>
    let α := proj σ k A
    let s := (a.comp α).comp C
    let u := fun l => if l = i then c (α (MvPolynomial.X l)) else a (α (MvPolynomial.X l))
    let φ := eval₂Hom s u
    have H : e.comp φ = (e.comp a).comp α := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ,s]
      intro l
      have hl := DFunLike.congr_fun he (α (MvPolynomial.X l))
      simp only [φ,RingHom.comp_apply,eval₂Hom_X',u]
      split
      · exact hl.symm
      rfl
    obtain ⟨T,_,d,y,r,hd,hr,hy,hφ⟩ := intermediate_lift P a e φ H
    have h₁ : r.comp (d.comp a) = r.comp y := by rw [← RingHom.comp_assoc,hr,hy]
    have h₂ : r.comp y = r.comp (d.comp c) := by rw [← RingHom.comp_assoc,hr,hy,he]
    have e₁ : ((d.comp a).comp α).comp C = (y.comp α).comp C := by
      rw [hφ]
      apply RingHom.ext
      intro z
      simp [φ,s]
    have e₂ : (y.comp α).comp C = ((d.comp c).comp α).comp C := by
      rw [← e₁]
      simp only [RingHom.comp_assoc] at hc ⊢
      rw [hc]
    have h₃ := one_coordinate p m j hj P _ _ _ h₁ e₁ i (by
      intro l hl
      rw [← RingHom.comp_apply y,hφ,RingHom.comp_apply d φ,eval₂Hom_X']
      simp [u,hl,α])
    have h₄ := ih y (d.comp c) r h₂ e₂ (by
      intro l hl
      rw [← RingHom.comp_apply y,hφ,RingHom.comp_apply d φ,eval₂Hom_X']
      by_cases h : l = i
      · simp [u,h,α]
      simp [u,h,α,hi l (by simp [h,hl])])
    apply Near.descend (spec d) (spec r) (by rw [spec_comp,hr])
    rw [← Category.assoc,← Category.assoc (spec d) (spec c),spec_comp,spec_comp]
    exact h₃.trans h₄ (agree_base p j hj _ _ e₁)

end Plane

end
end ConjectureE.CurveMap
