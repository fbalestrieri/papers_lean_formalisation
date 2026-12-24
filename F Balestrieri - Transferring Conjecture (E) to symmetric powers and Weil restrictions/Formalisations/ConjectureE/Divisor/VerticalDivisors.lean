import ConjectureE.Divisor.StalkDivisors

/-! # Vertical divisors over integral fibres -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

variable [IsIntegral X] [IsIntegral Y] {x : X}

theorem prime_assoc {a b : X.presheaf.stalk x} (ha : Prime a) (hb : Prime b)
    (h : primePoint ha = primePoint hb) : Associated a b := by
  apply (ha.dvd_prime_iff_associated hb).mp
  have e : Ideal.span {a} = Ideal.span {b} :=
    congrArg PrimeSpectrum.asIdeal ((X.fromSpecStalk x).isEmbedding.injective
      (show center x ⟨_,(Ideal.span_singleton_prime ha.ne_zero).mpr ha⟩ =
        center x ⟨_,(Ideal.span_singleton_prime hb.ne_zero).mpr hb⟩ from h))
  exact Ideal.mem_span_singleton.mp (e.symm ▸ Ideal.mem_span_singleton_self b)

theorem CodimOne.image (f : X ⟶ Y) [Flat f] [IsDominant f] (hx : CodimOne x)
    (h : f x ≠ genericPoint Y) : CodimOne (f x) := by
  refine ⟨h,fun y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := Flat.generalizingMap f hy
  rcases hx.2 _ hz with rfl|rfl
  · exact Or.inl (generic_image f)
  · exact Or.inr rfl

/-- Vertical divisors only test the fibres at codimension-one points.
This also applies to the regular locus of a family with nodal fibres. -/
class IntegralOverDivisors (f : X ⟶ Y) : Prop where
  integral : ∀ y : Y, CodimOne y → IsIntegral (f.fiber y)

instance (f : X ⟶ Y) [GeometricallyIntegral f] : IntegralOverDivisors f where
  integral y _ := GeometricallyIntegral.geometrically_isIntegral _ _ _
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))

theorem CodimOne.vertical_of_integral (f : X ⟶ Y) [IsDominant f] [IsIntegral (f.fiber (f x))]
    (hx : CodimOne x) (h : f x ≠ genericPoint Y) (z : X) (hz : f z = f x) :
    x ⤳ z := by
  let i := f.fiberι (f x)
  have hc : Set.range i = f ⁻¹' {f x} := f.range_fiberι _
  obtain ⟨v,hv⟩ := show x ∈ Set.range i from hc.symm ▸ (show f x = f x from rfl)
  obtain ⟨w,hw⟩ := show z ∈ Set.range i from hc.symm ▸ hz
  let t := genericPoint (f.fiber (f x))
  have hs (r : f.fiber (f x)) : i t ⤳ i r :=
    ((genericPoint_spec _).specializes trivial).map i.continuous
  have ht := hs v
  rw [hv] at ht
  rcases hx.2 _ ht with e|e
  · have H : i t ∈ Set.range i := ⟨t,rfl⟩
    rw [hc,e] at H
    exact (h ((show f (genericPoint X) = f x from H).symm.trans (generic_image f))).elim
  · exact e ▸ hw ▸ hs w

theorem CodimOne.over_divisor (f : X ⟶ Y) [IntegralOverDivisors f] [IsDominant f]
    (hx : CodimOne x) (h : CodimOne (f x)) (z : X) (hz : f z = f x) : x ⤳ z := by
  haveI := IntegralOverDivisors.integral (f := f) _ h
  exact hx.vertical_of_integral f h.1 z hz

end
end ConjectureE.Divisor
