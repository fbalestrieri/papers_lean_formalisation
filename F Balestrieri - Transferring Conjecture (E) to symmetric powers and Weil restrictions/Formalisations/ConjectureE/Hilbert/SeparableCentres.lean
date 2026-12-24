import ConjectureE.Hilbert.UniversalLine
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Separable centres for simultaneous Hilbert specialization -/

open Polynomial
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι : Type}

/-- With monic left polynomial there is no degree-drop factor in
the resultant after an arbitrary specialization of coefficients. -/
theorem monic_resultant_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R[X]} (m : f.Monic) (g : R[X]) (φ : R →+* S) :
    φ (f.resultant g) = (f.map φ).resultant (g.map φ) := by
  rw [← resultant_map_map,← m.natDegree_map φ]
  conv_lhs =>
    arg 4
    rw [← Nat.add_sub_cancel' (natDegree_map_le (p := g) (f := φ))]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,(m.map φ).coeff_natDegree,one_pow,one_mul]

/-- Over the polynomial ring, the equations in a Hilbert set are
monic, generically separable, and have no polynomial root. -/
structure Obstruction (F : (Parameters ι)[X]) : Prop where
  monic : F.Monic
  sep : (F.map (algebraMap (Parameters ι) (FractionRing (Parameters ι)))).Separable
  avoids : ∀ u, eval u F ≠ 0

theorem Obstruction.centres {F : (Parameters ι)[X]} (h : Obstruction F) :
    Generic fun a => (F.map (MvPolynomial.eval a)).Separable := by
  refine ⟨F.resultant F.derivative,?_,?_⟩
  · intro e
    let φ := algebraMap (Parameters ι) (FractionRing (Parameters ι))
    have he := monic_resultant_map h.monic F.derivative φ
    rw [e,_root_.map_zero,← derivative_map] at he
    exact resultant_ne_zero _ _ h.sep he.symm
  intro a ha
  rw [monic_resultant_map h.monic,← derivative_map] at ha
  exact (isUnit_resultant_iff_isCoprime (h.monic.map _)).mp (isUnit_iff_ne_zero.mpr ha)

end
end ConjectureE.Hilbert
