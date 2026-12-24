import ConjectureE.Implicit.MarkedOrder

/-! # Division on a plane curve over an étale base -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

variable (P : Movement b) (m : ℕ) {F : Type} [Field F] (a : R →+* F)

/-- A single neighbourhood and a polynomial identity there, with the
degree bounds needed at every valuation of the function field. -/
structure Division where
  Z : S
  good : P.Good Z
  k : ℕ
  d : ℕ
  cost : Cost b k
  bound : Bound b d P.start.G
  A : Solution b P.a.t P.w P.start.G m k (d+(m+1)*k+k) P.c.t Z a

namespace Division
variable {b P m a} (E : Division b P m a)

abbrev D := E.d+(m+1)*E.k+E.k
abbrev I := Vars b m E.k E.D
abbrev structureMap := E.A.s.comp C

section Evaluation
variable {T : Type} [CommRing T] (f : E.A.B →+* T) (φ : S →+* T)
    (hc : φ.comp (scalar S (R := R)) = f.comp E.structureMap)

def ev := eval₂Hom (σ := E.I) φ (fun i => f (E.A.s (X i)))
def numerator := E.ev f φ (H b P.a.t m E.k E.D)

theorem ev_const : (E.ev f φ).comp C = φ := by
  ext1
  exact eval₂Hom_C _ _ _

include hc in
theorem ev_coeff : (E.ev f φ).comp (constants (S := S) _) = f.comp E.A.s := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,constants,map_C,ev,eval₂Hom_C]
    exact DFunLike.congr_fun hc r
  intro i
  rw [RingHom.comp_apply,constants,map_X,ev,eval₂Hom_X']
  rfl

theorem ev_comp {W : Type} [CommRing W] (i : T →+* W) :
    i.comp (E.ev f φ) = E.ev (i.comp f) (i.comp φ) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,ev,ev,eval₂Hom_C,eval₂Hom_C]
    rfl
  intro j
  rw [RingHom.comp_apply,ev,ev,eval₂Hom_X',eval₂Hom_X']
  rfl

end Evaluation

variable {L K : Type} [Field L] [Field K] [Algebra L K]
    (f : E.A.B →+* L) (φ : S →+* K)
    (hc : φ.comp (scalar S (R := R)) = (algebraMap L K).comp (f.comp E.structureMap))

def ratio := E.numerator ((algebraMap L K).comp f) φ / φ (source P.a.t m E.k)

include hc in
theorem regular [Nontrivial S] (V : ValuationSubring K) (hv : ∀ l : L, algebraMap L K l ∈ V)
    (ht : φ (x R S) ∉ V) : Growth.Regular V (E.ratio f φ) := by
  apply Growth.cancels b V φ (fun r => ?_) P.a.t m E.k E.D (E.ev ((algebraMap L K).comp f) φ)
    le_rfl E.cost ht (E.ev_const _ _)
  · intro i
    rw [ev,eval₂Hom_X']
    exact hv _
  rw [← RingHom.comp_apply,hc]
  exact hv _

include hc in
theorem nonzero [Nontrivial S] (ht : Transcendental L (φ (x R S))) : E.ratio f φ ≠ 0 := by
  haveI : IsIntegrallyClosedIn (integralClosure L K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure L K) K)
  obtain ⟨V,h,hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show φ (x R S) ∉ (integralClosure L K).toSubring from
      fun hm => ht (IsIntegral.isAlgebraic hm))
  exact (E.regular f φ hc V (fun _ => h isIntegral_algebraMap) hV).nonzero

end Division

end Deformation
end
end ConjectureE.Implicit
