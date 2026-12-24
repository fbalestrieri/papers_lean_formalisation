import ConjectureE.CurveMap.CoordinateAgreement
import ConjectureE.Ultra.EtaleAgreement

/-! # Étale local agreement of point classes on every smooth proper scheme -/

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

variable {X T : Scheme.{0}} (p : X ⟶ space k) {F : Type} [CommRing F] [IsLocalRing F]

theorem pointed_presentation [Smooth p] (x : X) :
    ∃ (n : ℕ) (A : Type) (_ : CommRing A) (_ : Algebra (MvPolynomial (Fin n) k) A)
      (j : space A ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
        j ≫ p = spec (proj (Fin n) k A) ≫ spec C ∧
        Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) k) A) := by
  obtain ⟨S,j,f,n,hj,⟨y,hy⟩,e,hf⟩ := SmoothDimension.chart_dimension p x
  obtain ⟨g,eg,hg⟩ := hf.exists_etale_mvPolynomial
  let B := MvPolynomial (Fin n) k
  letI : Algebra B S := g.toAlgebra
  haveI : Algebra.Etale B S := RingHom.etale_algebraMap.mp hg
  obtain ⟨a,ha,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) y.asIdeal
  let A := Localization.Away a
  let l := spec (algebraMap S A)
  have hy' : y ∈ Set.range l := by
    have H := PrimeSpectrum.localization_away_comap_range A a
    exact (eq_iff_iff.mp congr(y ∈ $H)).mpr ha
  obtain ⟨z,hz⟩ := hy'
  have hi : (algebraMap B A).comp C = (algebraMap S A).comp f := by
    rw [IsScalarTower.algebraMap_eq B S A,RingHom.comp_assoc]
    exact congrArg ((algebraMap S A).comp ·) eg
  refine ⟨n,A,_,_,l ≫ j,inferInstance,⟨z,(congrArg j hz).trans hy⟩,?_,
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation⟩
  rw [Category.assoc,e,spec_comp,spec_comp,proj,hi]

theorem affine_pair {A : Type} [CommRing A] (j : space A ⟶ X) [IsOpenImmersion j]
    (x y : T ⟶ X) (z : space F ⟶ T) (he : z ≫ x = z ≫ y)
    (hz : (z ≫ x) (IsLocalRing.closedPoint F) ∈ Set.range j) :
    ∃ (R : CommRingCat.{0}) (l : Spec R ⟶ T) (e : R →+* F) (a c : A →+* R),
      IsOpenImmersion l ∧ spec e ≫ l = z ∧ l ≫ x = spec a ≫ j ∧ l ≫ y = spec c ≫ j := by
  let V := (x ⁻¹ᵁ j.opensRange) ⊓ (y ⁻¹ᵁ j.opensRange)
  have h : z (IsLocalRing.closedPoint F) ∈ V := by
    refine ⟨Scheme.Hom.mem_opensRange.mpr hz,Scheme.Hom.mem_opensRange.mpr ?_⟩
    rwa [he] at hz
  obtain ⟨R,l,hl,hz',hs⟩ := Scheme.exists_affine_mem_range_and_range_subset h
  have hr : Set.range z ⊆ Set.range l := by
    rintro _ ⟨t,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint t).map z.continuous).mem_open
      l.isOpenEmbedding.isOpen_range hz'
  let w := IsOpenImmersion.lift l z hr
  let e := (Spec.preimage w).hom
  have he : spec e ≫ l = z := by
    rw [show spec e = w from Spec.map_preimage w,IsOpenImmersion.lift_fac]
  have h₁ : Set.range (l ≫ x) ⊆ Set.range j := by
    rintro _ ⟨r,rfl⟩
    exact Scheme.Hom.mem_opensRange.mp (hs ⟨r,rfl⟩).1
  have h₂ : Set.range (l ≫ y) ⊆ Set.range j := by
    rintro _ ⟨r,rfl⟩
    exact Scheme.Hom.mem_opensRange.mp (hs ⟨r,rfl⟩).2
  let a := IsOpenImmersion.lift j _ h₁
  let c := IsOpenImmersion.lift j _ h₂
  refine ⟨R,l,e,(Spec.preimage a).hom,(Spec.preimage c).hom,hl,he,?_,?_⟩
  · rw [show spec (Spec.preimage a).hom = a from Spec.map_preimage a]
    exact (IsOpenImmersion.lift_fac ..).symm
  rw [show spec (Spec.preimage c).hom = c from Spec.map_preimage c]
  exact (IsOpenImmersion.lift_fac ..).symm

variable [IsProper p] [CharZero k]

/-- An étale agreement neighbourhood which carries the specified lift
of the diagonal over the whole local ring. -/
theorem etale_local [Smooth p] (n : ℕ) (hn : 0 < n) (x : space F ⟶ X) :
    Near p n (pullback.lift x x (show x ≫ p = x ≫ p from rfl))
      (pullback.fst p p) (pullback.snd p p) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let c : k →+* IsLocalRing.ResidueField F :=
    (IsLocalRing.residue F).comp (Spec.preimage (x ≫ p)).hom
  haveI : CharZero (IsLocalRing.ResidueField F) := charZero_of_injective_ringHom c.injective
  let z := pullback.lift x x (show x ≫ p = x ≫ p from rfl)
  let a := pullback.fst p p
  let b := pullback.snd p p
  change Near p (m+1) z a b
  have he : z ≫ a = z ≫ b := (pullback.lift_fst ..).trans (pullback.lift_snd ..).symm
  obtain ⟨d,A,_,_,j,hj,hz,h,⟨P⟩⟩ := pointed_presentation p ((z ≫ a) (IsLocalRing.closedPoint F))
  obtain ⟨R,l,e,f,g,_,hl,hf,hg⟩ := affine_pair j a b z he hz
  apply Near.descend l (spec e) hl
  rw [hf,hg]
  have H : e.comp f = e.comp g := by
    have E : spec (e.comp f) = spec (e.comp g) := by
      apply (cancel_mono j).mp
      rw [← spec_comp,← spec_comp,Category.assoc,Category.assoc,← hf,← hg,
        ← Category.assoc,← Category.assoc (spec e) l,hl,he]
    exact CommRingCat.hom_ext_iff.mp (Spec.map_injective E)
  have H' : (f.comp (proj (Fin d) k A)).comp C = (g.comp (proj (Fin d) k A)).comp C := by
    have he' : (spec f ≫ j) ≫ p = (spec g ≫ j) ≫ p := by
      rw [← hf,← hg,Category.assoc,Category.assoc]
      exact congrArg (l ≫ ·) pullback.condition
    rw [Category.assoc,Category.assoc,h,← Category.assoc,← Category.assoc (spec g),
      spec_comp,spec_comp,spec_comp,spec_comp] at he'
    exact CommRingCat.hom_ext_iff.mp (Spec.map_injective he')
  exact coordinates p m j h P f g e H H' Finset.univ (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- Point classes modulo every positive integer agree étale locally
at the diagonal, uniformly for all specialisations to fields. -/
theorem etale_agreement [Smooth p] (n : ℕ) (hn : 0 < n) : Ultra.EtaleAgreement p n :=
  fun _ _ _ x => etale_local p n hn x

end Plane

end
end ConjectureE.CurveMap
