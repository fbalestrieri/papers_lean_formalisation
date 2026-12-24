import Transfer.BirationalAffine

/-! # Resolving projective rational maps at all local rings -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open TopologicalSpace CurveMap ChowFiniteOrder ProjectiveSpace

open scoped nonZeroDivisors

variable {ι : Type} {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]

/-- Over a local domain, one nonzero entry of a vector generating a
principal ideal divides all the others. -/
theorem pivot (u : ι → A) (a : A) (h : Ideal.span (Set.range u) = Ideal.span {a})
    (i : ι) (hi : u i ≠ 0) : ∃ j, u j ≠ 0 ∧ ∀ t, u j ∣ u t := by
  have hd (t) : a ∣ u t := Ideal.mem_span_singleton.mp
    (h.le (Ideal.subset_span (Set.mem_range_self t)))
  have ha : a ≠ 0 := by
    intro e
    exact hi (zero_dvd_iff.mp (e ▸ hd i))
  choose b hb using hd
  have hu : ∃ j, IsUnit (b j) := by
    by_contra! h'
    have hle : Ideal.span (Set.range u) ≤ Ideal.span {a} * IsLocalRing.maximalIdeal A := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Ideal.mem_span_singleton_mul.mpr ⟨b j,h' j,(hb j).symm⟩
    obtain ⟨v,hv,he⟩ := Ideal.mem_span_singleton_mul.mp
      (hle (h.ge (Ideal.subset_span (Set.mem_singleton a))))
    have ev := mul_left_cancel₀ ha (he.trans (mul_one a).symm)
    exact (show ¬IsUnit v from hv) (by rw [ev]; exact isUnit_one)
  obtain ⟨j,hj⟩ := hu
  refine ⟨j,by rw [hb]; exact mul_ne_zero ha hj.ne_zero,fun t => ?_⟩
  rw [hb j,hb t]
  exact mul_dvd_mul_left _ hj.dvd

/-- After changing the normalizing coordinate, the projective vector
extends over the local ring. -/
theorem integral_ratios (u : ι → A) (a : A) (h : Ideal.span (Set.range u) = Ideal.span {a})
    (r : A →+* K) (y : ι → K) (i : ι) (hi : y i = 1) (d : K) (hd : d ≠ 0)
    (hu : ∀ t, r (u t) = d * y t) :
    ∃ (v : ι → A) (j : ι), v j = 1 ∧ ∀ t, y t = y j * r (v t) := by
  have hn : u i ≠ 0 := by
    intro e
    exact hd (by simpa [e,hi] using (hu i).symm)
  obtain ⟨j,hj,hdiv⟩ := pivot u a h i hn
  choose v hv using hdiv
  refine ⟨v,j,mul_left_cancel₀ hj ((hv j).symm.trans (mul_one _).symm),fun t => ?_⟩
  apply mul_left_cancel₀ hd
  rw [← hu t,← mul_assoc,← hu j,hv t,map_mul]

end
end ConjectureE.Transfer.Birational
