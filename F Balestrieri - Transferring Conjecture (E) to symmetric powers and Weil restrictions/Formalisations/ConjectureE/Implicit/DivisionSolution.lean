import ConjectureE.Implicit.DivisionSupport

/-! # A pointed étale solution of the curve equation with controlled support -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open FiniteSupport
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

variable (t w : R) (G : S) (m N D : ℕ)

variable (t' : R) (Z : S) {F : Type} [Field F] (a : R →+* F)

/-- Solutions are tested in the function field and the residue fields of the
curve. The same étale neighbourhood works in all tests. -/
structure Solution where
  B : Type
  [ring : CommRing B]
  s : MvPolynomial (Vars b m N D) R →+* B
  e : B →+* F
  etale : (s.comp C).Etale
  at_origin : e.comp s = origin a
  zero : ∀ i : Vars b m N D, s (component (part b i) (system b t w G m N D)) = 0
  regular : ∀ (T : Type) [CommRing T] [Nontrivial T] (f : B →+* T)
    (φ : MvPolynomial (Vars b m N D) S →+* T),
    φ.comp (constants (S := S) _) = f.comp s → φ (loci b t m N D t') = 0 →
    φ (unitFactor b w Z m N D) ≠ 0

attribute [instance] Solution.ring

namespace Solution
variable {b t w G m N D t' Z a} (A : Solution b t w G m N D t' Z a)
    {T : Type} [CommRing T] (f : A.B →+* T)
    (φ : MvPolynomial (Vars b m N D) S →+* T)
    (hc : φ.comp (constants (S := S) _) = f.comp A.s)

include hc in
theorem evaluate [Nontrivial S] {k d : ℕ} (hk : k ≤ N) (cost : Cost b k)
    (hg : Bound b d G) (hd : d+(m+1)*k+k ≤ D) :
    φ (H b t m N D) * φ (U b m N D) =
      φ (C (target t w G)) * φ (Q b m N D) ^ (m+1) := by
  have he : (φ.comp C).comp (scalar S (R := R)) = f.comp (A.s.comp C) := by
    apply RingHom.ext
    intro r
    have H := DFunLike.congr_fun hc (C r)
    rw [RingHom.comp_apply,constants,map_C] at H
    exact H
  have h := vanish b _ (bound_system b t w G m N D hk cost hg hd) A.s A.zero (φ.comp C) f he
  have e : eval₂Hom (φ.comp C) (fun i => f (A.s (X i))) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact eval₂Hom_C _ _ _
    intro i
    have H := DFunLike.congr_fun hc (X i)
    rw [RingHom.comp_apply,constants,map_X] at H
    simpa using H.symm
  rw [e,system,map_sub,sub_eq_zero,map_mul,map_mul,map_pow] at h
  exact h

end Solution

end Deformation
end
end ConjectureE.Implicit
