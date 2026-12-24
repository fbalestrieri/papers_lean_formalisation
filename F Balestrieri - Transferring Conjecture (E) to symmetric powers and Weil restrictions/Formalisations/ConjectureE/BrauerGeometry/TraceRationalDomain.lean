import ConjectureE.BrauerGeometry.TraceGeneration
import ConjectureE.GeometricCohomology.PrimeOrder

/-! # Extension of rational maps to proper varieties at prime divisors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open CurveMap Divisor ChowFiniteOrder
variable [AlgebraicGeometry.IsIntegral X]

theorem stalk_valuation {x : X} (hx : CodimOne x)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    ValuationRing (X.presheaf.stalk x) := by
  obtain ⟨π,hπ⟩ := prime_at hx.1
  haveI : PreValuationRing (X.presheaf.stalk x) := by
    constructor
    intro a b
    by_cases ha : a = 0
    · exact ⟨0,Or.inr (by rw [ha,mul_zero])⟩
    by_cases hb : b = 0
    · exact ⟨0,Or.inl (by rw [hb,mul_zero])⟩
    obtain ⟨i,hi⟩ := hx.factor hπ a ha
    obtain ⟨j,hj⟩ := hx.factor hπ b hb
    rcases le_total i j with h|h
    · obtain ⟨c,hc⟩ := hi.symm.dvd.trans ((pow_dvd_pow π h).trans hj.dvd)
      exact ⟨c,Or.inl hc.symm⟩
    obtain ⟨c,hc⟩ := hj.symm.dvd.trans ((pow_dvd_pow π h).trans hi.dvd)
    exact ⟨c,Or.inr hc.symm⟩
  exact ValuationRing.mk

theorem generic_from_stalk (g : X.PartialMap Y) {x : X} (h : x ∈ g.domain) :
    genericTo X x ≫ g.fromSpecStalkOfMem h = g.fromFunctionField := by
  have e : genericTo X x ≫ g.domain.fromSpecStalkOfMem x h =
      g.domain.fromSpecStalkOfMem (genericPoint X)
        ((genericPoint_specializes _).mem_open g.domain.2 g.dense_domain.nonempty.choose_spec) := by
    apply (cancel_mono g.domain.ι).mp
    rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,Scheme.Opens.fromSpecStalkOfMem_ι,
      genericTo_stalk]
  change _ ≫ _ ≫ g.hom = _
  rw [← Category.assoc,e]
  rfl

theorem defined_at_divisor [CharZero k] (p : X ⟶ space k) [Smooth p]
    (q : Y ⟶ space k) [IsProper q] (g : X.PartialMap Y)
    (hg : g.hom ≫ q = g.domain.ι ≫ p) (x : X) (hx : CodimOne x) :
    x ∈ g.toRationalMap.domain := by
  haveI := Projection.factorial_stalk p x
  haveI := stalk_valuation hx
  have he : g.fromFunctionField ≫ q = genericTo X x ≫ X.fromSpecStalk x ≫ p := by
    rw [← Category.assoc,genericTo_stalk]
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc,hg,← Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι]
  let c : ValuativeCommSq q :=
    ⟨X.presheaf.stalk x,X.functionField,g.fromFunctionField,X.fromSpecStalk x ≫ p,⟨he⟩⟩
  have hc : (@UniversallyClosed : MorphismProperty Scheme) q := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  letI : c.commSq.HasLift := hc.1 c
  let φ : Spec (X.presheaf.stalk x) ⟶ Y := c.commSq.lift
  have hφ : φ ≫ q = X.fromSpecStalk x ≫ p := c.commSq.fac_right
  let v := Scheme.PartialMap.ofFromSpecStalk p q φ hφ
  have hv : x ∈ v.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk p q φ hφ
  apply Scheme.RationalMap.mem_domain.mpr
  refine ⟨v,hv,Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  change v.fromFunctionField = g.fromFunctionField
  rw [← generic_from_stalk v hv]
  have h' : v.fromSpecStalkOfMem hv = φ :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk p q φ hφ
  rw [h']
  exact c.commSq.fac_left

end
end ConjectureE.BrauerGeometry.Trace
