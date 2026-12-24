import ConjectureE.EtaleFibre.FibreResolvents
import ConjectureE.Hilbert.FullSpecialization

/-! # Hilbert specialization for arbitrary finite quotients of the fundamental group -/

open Polynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
open Hilbert LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω]
    [Algebra (Parameters ι) A] {G : Type} [Group G] [Finite G]

def fullAt (ρ : Fundamental A Ω →* G) (t : ι → ℚ) : Prop :=
  ∀ q : A →+* ℚ, q.comp (algebraMap (Parameters ι) A) = MvPolynomial.eval t →
    ∀ T : RationalPath Ω q, (ρ.comp (sectionAt q T)).range = ρ.range

/-- All choices of paths work on one Hilbert subset of the base. -/
theorem full_large (P : Parameters ι) (hp : P ≠ 0) [IsLocalization.Away P A]
    (inj : Function.Injective (algebraMap A Ω)) (ρ : Fundamental A Ω →* G)
    (ho : IsOpen (ρ.ker : Set (Fundamental A Ω))) : Large P (fullAt ρ) := by
  have nd := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp)
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A nd
  letI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A _ nd
  let J := {H : Subgroup G // ¬ρ.range ≤ H}
  choose F o d using fun j : J => detect_section inj P ρ ho j.val j.property
  refine ⟨J,inferInstance,F,o,?_⟩
  intro t _ no q hq T
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact ⟨sectionAt q T g,rfl⟩
  by_contra hn
  let j : J := ⟨(ρ.comp (sectionAt q T)).range,hn⟩
  obtain ⟨r,hr⟩ := d j t q hq T le_rfl
  exact no j r hr

def rationalPoint (A : Type) [CommRing A] [Algebra (Parameters ι) A]
    (P : Parameters ι) [IsLocalization.Away P A] (t : ι → ℚ) (ht : MvPolynomial.eval t P ≠ 0) :
    A →+* ℚ := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr ht)

theorem rationalPoint_comp (P : Parameters ι) [IsLocalization.Away P A] (t : ι → ℚ)
    (ht : MvPolynomial.eval t P ≠ 0) :
    (rationalPoint A P t ht).comp (algebraMap (Parameters ι) A) = MvPolynomial.eval t :=
  by
    unfold rationalPoint
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,IsLocalization.Away.lift_eq]

end
end ConjectureE.EtaleFibre
