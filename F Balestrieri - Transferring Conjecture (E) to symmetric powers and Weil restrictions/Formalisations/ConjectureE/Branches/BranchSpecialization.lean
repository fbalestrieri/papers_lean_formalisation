import ConjectureE.Branches.BranchRank
import Mathlib.RingTheory.Artinian.Ring

/-! # A local multiplicity bound under collision of branches -/

open Module
open scoped TensorProduct
namespace ConjectureE.Branches
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {R C B ι F A : Type} [CommRing R] [CommRing C] [CommRing B]
    [Algebra R C] [Algebra R B] [Field F] [Algebra R F]
    [CommRing A] [Algebra R A] [Algebra F A] [Algebra C A]
    [IsScalarTower R F A] [IsScalarTower R C A] [Algebra.IsPushout R F C A]

variable (F) (A) (f : ι → C →ₐ[R] B)

/-- A single quotient of the special fibre controls all the branches
through the specified point. -/
def specialize : A →ₐ[F] F ⊗[R] (joint f).range :=
  (Algebra.TensorProduct.map (AlgHom.id F F) (joint f).rangeRestrict).comp
    (Algebra.IsPushout.equiv R F C A).symm.toAlgHom

theorem specialize_surjective : Function.Surjective (specialize F A f) :=
  (Algebra.TensorProduct.map_surjective (AlgHom.id F F) (joint f).rangeRestrict
    Function.surjective_id (joint f).rangeRestrict_surjective).comp
      (Algebra.IsPushout.equiv R F C A).symm.surjective

theorem specialize_unit [Fintype ι] [Module.Finite R B] (c : C) (h : ∀ i, IsUnit (f i c)) :
    IsUnit (specialize F A f (algebraMap C A c)) := by
  let e := Algebra.IsPushout.equiv R F C A
  have he : e.symm (algebraMap C A c) = 1 ⊗ₜ[R] c := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  change IsUnit (Algebra.TensorProduct.map (AlgHom.id F F) (joint f).rangeRestrict
    (e.symm (algebraMap C A c)))
  rw [he, Algebra.TensorProduct.map_tmul, map_one]
  exact (joint_unit f c h).map (Algebra.TensorProduct.includeRight :
    (joint f).range →ₐ[R] F ⊗[R] (joint f).range)

include F in
theorem special_surjective (h : Function.Surjective (algebraMap R F)) :
    Function.Surjective (algebraMap C A) := by
  intro a
  obtain ⟨x,hx⟩ := (Algebra.IsPushout.equiv R F C A).surjective a
  obtain ⟨c,rfl⟩ := Algebra.TensorProduct.includeRight_surjective C h x
  exact ⟨c, by simpa only [Algebra.TensorProduct.includeRight_apply,
    Algebra.IsPushout.equiv_tmul, map_one, one_mul] using hx⟩

variable {A} [Fintype ι] [Module.Finite R B] (p : PrimeSpectrum A)
    (red : Function.Surjective (algebraMap R F))
    (above : ∀ c, algebraMap C A c ∉ p.asIdeal → ∀ i, IsUnit (f i c))

include red above in
theorem special_quotient :
    ∃ a : Localization.AtPrime p.asIdeal →ₐ[F] F ⊗[R] (joint f).range,
      Function.Surjective a := by
  let h := specialize F A f
  have hu (x : p.asIdeal.primeCompl) : IsUnit (h.toRingHom x) := by
    obtain ⟨c,hc⟩ := special_surjective (C := C) F A red x.val
    rw [← hc]
    exact specialize_unit F A f c (above c (hc.symm ▸ x.property))
  let a : Localization.AtPrime p.asIdeal →ₐ[F] F ⊗[R] (joint f).range :=
    { IsLocalization.lift hu with
      commutes' := fun t => by
        rw [IsScalarTower.algebraMap_apply F A (Localization.AtPrime p.asIdeal)]
        exact (IsLocalization.lift_eq hu _).trans (h.commutes t) }
  refine ⟨a, fun b => ?_⟩
  obtain ⟨x,hx⟩ := specialize_surjective F A f b
  exact ⟨algebraMap A _ x, (IsLocalization.lift_eq hu x).trans hx⟩

include red above in
theorem collision_bound [IsDomain R] [IsPrincipalIdealRing R] [IsDomain B]
    [Free R B] [Module.Finite R C] [Module.Finite F A]
    (sep : Separated f) (onto : ∀ i, Function.Surjective (f i)) :
    Fintype.card ι * finrank R B ≤ finrank F (Localization.AtPrime p.asIdeal) := by
  haveI := IsArtinianRing.of_finite F A
  haveI : Module.Finite F (Localization.AtPrime p.asIdeal) :=
    Module.Finite.of_surjective
      (IsScalarTower.toAlgHom F A (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl _)
  haveI := free f
  obtain ⟨a,ha⟩ := special_quotient F f p red above
  rw [← full_rank f sep onto, ← Module.finrank_baseChange (R := F)]
  exact LinearMap.finrank_le_finrank_of_surjective (f := a.toLinearMap) ha

end
end ConjectureE.Branches
