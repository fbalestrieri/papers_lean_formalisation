import ConjectureE.Ultra.UltraAffineCurves
import ConjectureE.Ultra.PencilFields
import ConjectureE.Ultra.UniversalDomains

/-! # The one-dimensional alternative for a finite set of generators -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {A : Type} [CommRing A] [Algebra F A] [IsDomain A] [Algebra.FiniteType F A]
    [Algebra A L] [IsScalarTower F A L] [IsFractionRing A L]

omit [Algebra.FiniteType F A] [IsDomain A] in
theorem finite_over {K : Type} [Field K] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
    (s : Finset A) (hs : Algebra.adjoin F (↑s : Set A) = ⊤)
    (h : ∀ a ∈ s, IsIntegral K (algebraMap A L a)) : FiniteDimensional K L := by
  let t := (algebraMap A L) '' (↑s : Set A)
  let D := IntermediateField.adjoin K t
  haveI : Finite t := (s.finite_toSet.image _).to_subtype
  haveI : FiniteDimensional K D := IntermediateField.finiteDimensional_adjoin
    fun _ ⟨a,ha,he⟩ => he ▸ h a ha
  have hd (a : A) : algebraMap A L a ∈ D := by
    have ha : a ∈ Algebra.adjoin F (↑s : Set A) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact IntermediateField.subset_adjoin K t ⟨a,ha,rfl⟩
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply F K L]
      exact D.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact D.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact D.mul_mem ha hb
  apply Module.Finite.of_surjective D.val.toLinearMap
  intro z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A z
  exact ⟨⟨_,D.div_mem (hd a) (hd b)⟩,rfl⟩

omit [Algebra.FiniteType F A] in
theorem algebraic_generators (s : Finset A) (hs : Algebra.adjoin F (↑s : Set A) = ⊤)
    (u : UniversalDomain F L) (h : ∀ a ∈ s, IsIntegral F (algebraMap A L a)) :
    DensePoints F A := by
  haveI : FiniteDimensional F L := finite_over s hs h
  let j := IsScalarTower.toAlgHom F A L
  have hj : Function.Injective j := IsFractionRing.injective A L
  haveI : Module.Finite F A := Module.Finite.of_injective j.toLinearMap hj
  haveI : IsDomain (L ⊗[F] A) :=
    (UniversalDomain.of_injective u j hj) L
  let e := AlgEquiv.ofBijective (Algebra.ofId F A)
    ⟨(algebraMap F A).injective,finite_trivial j⟩
  exact fun w hw => ⟨e.symm.toAlgHom,(map_ne_zero_iff e.symm e.symm.injective).mpr hw⟩

omit [IsDomain A] in
theorem line_model [CharZero F] [Algebra F[X] L] [IsScalarTower F F[X] L]
    [Algebra (Line F) L] [IsScalarTower F[X] (Line F) L] [FiniteDimensional (Line F) L]
    (planes : PlanePoints F) (u : UniversalDomain F L) : DensePoints F A := by
  obtain ⟨S,_,⟨b⟩⟩ := LocalPoints.integral_model F[X] (Line F) L
  letI : Algebra F S := Algebra.compHom S (algebraMap F F[X])
  haveI : IsScalarTower F F[X] S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F S L := by
    refine IsScalarTower.of_algebraMap_eq (R := F) (S := S) (A := L) fun a => ?_
    rw [IsScalarTower.algebraMap_apply F F[X] L]
    rfl
  haveI := u L
  haveI : IsDomain (S ⊗[F] S) := square_subring (IsScalarTower.toAlgHom F S L)
    (IsFractionRing.injective S L)
  exact specialization (planes S b) (IsScalarTower.toAlgHom F A L) (IsFractionRing.injective A L)

theorem no_pair [CharZero F] (planes : PlanePoints F) (u : UniversalDomain F L)
    (s : Finset A) (hs : Algebra.adjoin F (↑s : Set A) = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ¬Function.Injective (atPair F (algebraMap A L a) (algebraMap A L b))) :
    DensePoints F A := by
  by_cases halg : ∀ a ∈ s, IsIntegral F (algebraMap A L a)
  · exact algebraic_generators s hs u halg
  push Not at halg
  obtain ⟨b,hb,hb'⟩ := halg
  let y := algebraMap A L b
  let f := (aeval y : F[X] →ₐ[F] L)
  have hy : Transcendental F y := fun he => hb' he.isIntegral
  have hf : Function.Injective f := transcendental_iff_injective.mp hy
  letI : Algebra F[X] L := f.toRingHom.toAlgebra
  haveI : IsScalarTower F F[X] L := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  haveI : FaithfulSMul F[X] L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  letI : Algebra (Line F) L := FractionRing.liftAlgebra F[X] L
  haveI : IsScalarTower F (Line F) L := IsScalarTower.to₁₃₄ F F[X] (Line F) L
  haveI : FiniteDimensional (Line F) L := by
    apply finite_over s hs
    intro a ha
    by_cases he : a = b
    · subst a
      change IsIntegral (Line F) y
      have e : y = algebraMap (Line F) L (embed F X) := by
        rw [embed,← IsScalarTower.algebraMap_apply]
        exact (aeval_X y).symm
      rw [e]
      exact isIntegral_algebraMap
    apply IsAlgebraic.isIntegral
    apply (IsFractionRing.isAlgebraic_iff F[X] (Line F) L).mp
    by_contra ht
    exact h a ha b hb he (transcendental_iff_injective.mp ht)
  exact line_model (A := A) planes u

end Pencil
end
end ConjectureE.Ultra
