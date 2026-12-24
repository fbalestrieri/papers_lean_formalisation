import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Lifting étale points over a Henselian local ring -/

open Polynomial
namespace ConjectureE.Hensel
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {R S F : Type} [CommRing R] [CommRing S] [Field F] [HenselianLocalRing R]
    (π : R →+* F) (hp : Function.Surjective π)

include hp in
theorem standard [Algebra R S] [Algebra.IsStandardEtale R S]
    (x : S →+* F) (e : x.comp (algebraMap R S) = π) :
    ∃ y : S →+* R, y.comp (algebraMap R S) = RingHom.id R ∧ π.comp y = x := by
  letI := π.toAlgebra
  let u : S →ₐ[R] F := { x with commutes' := fun a => DFunLike.congr_fun e a }
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)
  have h := P.hasMap.map u
  have he : P.f.eval₂ π (u P.x) = 0 := h.1
  have hd : P.f.derivative.eval₂ π (u P.x) ≠ 0 := (h.isUnit_derivative_f P.P).ne_zero
  have step := (HenselianLocalRing.TFAE R).out 0 2
  obtain ⟨z,hz,ez⟩ := step.mp inferInstance π hp P.f P.monic_f _ he hd
  have hm : P.P.HasMap z := by
    refine ⟨?_,?_⟩
    · simpa only [coe_aeval_eq_eval] using (show P.f.eval z = 0 from hz)
    simp only [coe_aeval_eq_eval]
    by_contra hn
    have hg : P.g.eval z ∈ IsLocalRing.maximalIdeal R := hn
    rw [← IsLocalRing.ker_eq_maximalIdeal π hp,RingHom.mem_ker,← eval₂_at_apply,ez] at hg
    exact h.2.ne_zero hg
  let v : S →ₐ[R] R := (P.P.lift z hm).comp P.equivRing.toAlgHom
  have eq : (Algebra.ofId R F).comp v = u := by
    apply P.hom_ext
    change π (P.P.lift z hm (P.equivRing P.x)) = u P.x
    rw [P.equivRing_x,P.P.lift_X,ez]
  exact ⟨v.toRingHom,v.comp_algebraMap,congrArg AlgHom.toRingHom eq⟩

include hp in
/-- A point of the closed fibre of an étale algebra lifts to a
section with the prescribed reduction. -/
theorem etale (f : R →+* S) (hf : f.Etale) (x : S →+* F) (hx : x.comp f = π) :
    ∃ y : S →+* R, y.comp f = RingHom.id R ∧ π.comp y = x := by
  letI := f.toAlgebra
  haveI := RingHom.etale_algebraMap.mp hf
  haveI := RingHom.ker_isPrime x
  obtain ⟨g,hg,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker x)
  let A := Localization.Away g
  have hu : IsUnit (x g) := isUnit_iff_ne_zero.mpr hg
  let x' : A →+* F := IsLocalization.Away.lift g hu
  have hx' : x'.comp (algebraMap R A) = π := by
    rw [IsScalarTower.algebraMap_eq R S A,← hx]
    ext a
    exact IsLocalization.Away.lift_eq g hu (f a)
  obtain ⟨y,hy,ey⟩ := standard π hp x' hx'
  rw [IsScalarTower.algebraMap_eq R S A,← RingHom.comp_assoc] at hy
  refine ⟨y.comp (algebraMap S A),hy,?_⟩
  rw [← RingHom.comp_assoc,ey]
  exact RingHom.ext fun a => IsLocalization.Away.lift_eq g hu a

end
end ConjectureE.Hensel
