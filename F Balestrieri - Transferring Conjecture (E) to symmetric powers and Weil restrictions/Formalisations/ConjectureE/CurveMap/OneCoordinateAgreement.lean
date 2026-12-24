import ConjectureE.CurveMap.RestrictedAgreement

/-! # Changing just one coordinate in affine space -/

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

abbrev proj (σ : Type) (k A : Type) [Field k] [CommRing A] [Algebra (MvPolynomial σ k) A] :=
  algebraMap (MvPolynomial σ k) A

variable (a c : A →+* R) (e : R →+* F) (he : e.comp a = e.comp c)
    (hc : (a.comp (proj σ k A)).comp C = (c.comp (proj σ k A)).comp C)

include hj hc in
omit [IsProper p] [Mono j] in
theorem agree_base : (spec a ≫ j) ≫ p = (spec c ≫ j) ≫ p := by
  rw [Category.assoc,Category.assoc,hj,← Category.assoc,← Category.assoc (spec c)]
  rw [spec_comp,spec_comp,spec_comp,spec_comp,hc]

include hj P he hc in
theorem one_coordinate [CharZero k] [IsLocalRing F] [CharZero (IsLocalRing.ResidueField F)] (i : σ)
    (hi : ∀ l : σ, l ≠ i → a (proj σ k A (MvPolynomial.X l)) = c (proj σ k A (MvPolynomial.X l))) :
    Near p (m+1) (spec e) (spec a ≫ j) (spec c ≫ j) := by
  let s := (a.comp (proj σ k A)).comp C
  let u := fun l => a (proj σ k A (MvPolynomial.X l))
  let v := fun l => c (proj σ k A (MvPolynomial.X l))
  let φ : MvPolynomial σ k →+* R[X] := eval₂Hom (Polynomial.C.comp s)
    (fun l => if l = i then Polynomial.X else Polynomial.C (u l))
  have hs : φ.comp C = Polynomial.C.comp s := RingHom.ext fun r => eval₂Hom_C _ _ _
  have ht : φ (MvPolynomial.X i) = Polynomial.X := by simp [φ]
  have ha : a.comp (proj σ k A) = (Polynomial.evalRingHom (u i)).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply (Polynomial.evalRingHom _),← RingHom.comp_apply φ C,hs,
        RingHom.comp_apply Polynomial.C,Polynomial.coe_evalRingHom,Polynomial.eval_C]
      rfl
    intro l
    by_cases h : l = i <;> simp [φ,h,u]
  have hd : c.comp (proj σ k A) = (Polynomial.evalRingHom (v i)).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply (Polynomial.evalRingHom _),← RingHom.comp_apply φ C,hs,
        RingHom.comp_apply Polynomial.C,Polynomial.coe_evalRingHom,Polynomial.eval_C]
      exact DFunLike.congr_fun hc.symm r
    intro l
    by_cases h : l = i
    · simp [φ,h,v]
    simp [φ,h,u,hi l h]
  exact line_near p m j C hj s P φ hs ⟨_,ht⟩ a c (u i) (v i) ha hd e he
    (DFunLike.congr_fun he (proj σ k A (MvPolynomial.X i)))

theorem projection_etale (P : StandardEtalePresentation (MvPolynomial σ k) A) :
    Etale (spec (proj σ k A)) := by
  haveI : Algebra.IsStandardEtale (MvPolynomial σ k) A := ⟨⟨P⟩⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

include he P in
omit [Mono j] in
theorem no_coordinate (h : a.comp (proj σ k A) = c.comp (proj σ k A)) :
    Near p (m+1) (spec e) (spec a ≫ j) (spec c ≫ j) := by
  let l := spec (proj σ k A)
  haveI : Etale l := projection_etale P
  have hh : spec a ≫ l = spec c ≫ l := by rw [show l = _ from rfl,spec_comp,spec_comp,h]
  let w := pullback.lift _ _ hh
  let v := pullback.diagonal l
  let f := pullback.fst w v
  let g := pullback.snd w v
  have hc : f ≫ w = g ≫ v := pullback.condition
  have eq : f ≫ spec a = f ≫ spec c := by
    have H₁ := congrArg (· ≫ pullback.fst l l) hc
    have H₂ := congrArg (· ≫ pullback.snd l l) hc
    simp only [w,v,Category.assoc,pullback.lift_fst,pullback.lift_snd,pullback.diagonal_fst,
      pullback.diagonal_snd] at H₁ H₂
    exact H₁.trans H₂.symm
  have hz : spec e ≫ w = (spec e ≫ spec a) ≫ v := by
    apply pullback.hom_ext
    · simp [w,v]
    simp [w,v,spec_comp,he]
  refine ⟨_,f,inferInstance,?_,pullback.lift _ _ hz,pullback.lift_fst ..⟩
  rw [← Category.assoc,eq,Category.assoc]
  exact fun _ _ _ _ _ _ _ => rfl

end Plane

end
end ConjectureE.CurveMap
