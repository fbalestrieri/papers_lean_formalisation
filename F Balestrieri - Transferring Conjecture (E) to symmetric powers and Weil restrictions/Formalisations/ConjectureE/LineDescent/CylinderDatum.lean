import ConjectureE.LineDescent.InvertibleDatum
import ConjectureE.PowerFree.SpreadRadical
import Mathlib.RingTheory.UniqueFactorizationDomain.ClassGroup

/-! # Trivializing a multiplicative descent datum along an affine cylinder -/

open scoped TensorProduct nonZeroDivisors Polynomial
namespace ConjectureE.LineDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

variable {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsNoetherianRing A]

omit [IsDomain A] in
theorem generator_near (M : Submonoid A) (D : Type) [CommRing D] [IsDomain D]
    [Algebra A D] [IsLocalization M D] [UniqueFactorizationMonoid D]
    (hinj : Function.Injective (algebraMap A D)) (I J : Ideal A) {a : A} (ha : a ≠ 0)
    (he : I * J = Ideal.span {a}) :
    ∃ r : A, ∃ s ∈ M, r ≠ 0 ∧ r ∈ I ∧ ∀ x ∈ I, s * x ∈ Ideal.span {r} := by
  let f := algebraMap A D
  have e : I.map f * J.map f = Ideal.span {f a} := by
    rw [← Ideal.map_mul,he,Ideal.map_span,Set.image_singleton]
  have hn : I.map f * J.map f ≠ 0 := by
    rw [e]
    exact mt Ideal.span_singleton_eq_bot.mp ((map_ne_zero_iff _ hinj).mpr ha)
  have hp : (I.map f).IsPrincipal :=
    NormalizedGCDMonoid.isPrincipal_of_exists_mul_ne_zero_isPrincipal
      ⟨_,hn,by rw [e]; infer_instance⟩
  obtain ⟨b,hb⟩ := hp.principal
  change I.map f = Ideal.span {b} at hb
  obtain ⟨⟨r,t⟩,ht⟩ := (IsLocalization.mem_map_algebraMap_iff M D (I := I) (z := b)).mp
    (by rw [show algebraMap A D = f from rfl,hb]; exact Ideal.subset_span (by simp))
  have eq : I.map f = (Ideal.span {r.val}).map f := by
    rw [Ideal.map_span,Set.image_singleton,hb,show f r.val = b * f t.val from ht.symm,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units D t)]
  have hr : r.val ≠ 0 := by
    intro hz
    rw [eq,hz,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.map_bot,Ideal.bot_mul] at hn
    exact hn rfl
  obtain ⟨s,hs,h⟩ := PowerFree.clear_ideal_map M D I _ eq.le
  exact ⟨r.val,s,hs,hr,r.property,h⟩

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

theorem cylinder_solution [Algebra A[X] B] [Module.FaithfullyFlat A[X] B]
    (P : Ideal A) [P.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime P)]
    (d : (B ⊗[A[X]] B)ˣ) (hd : Equation d.val) :
    ∃ (s : A) (_ : s ∉ P) (c : B), c ∣ algebraMap A[X] B (Polynomial.C s) ∧
      right A[X] B c = left A[X] B c * d.val := by
  let M := P.primeCompl.map Polynomial.C
  let D := (Localization.AtPrime P)[X]
  have hi : Function.Injective (algebraMap A[X] D) :=
    Polynomial.map_injective _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  obtain ⟨b,a,J,ha,he,hb⟩ := invertible_solution d hd
  obtain ⟨r,_,⟨s,hs,rfl⟩,hr,hm,h⟩ := generator_near M D hi _ J ha he
  exact ⟨s,hs,scale_solution hb hr hm h⟩

end
end ConjectureE.LineDescent
