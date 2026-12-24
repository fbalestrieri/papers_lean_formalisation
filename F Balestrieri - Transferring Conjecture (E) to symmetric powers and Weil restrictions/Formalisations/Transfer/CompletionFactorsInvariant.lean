import ConjectureE.SheafLift.AdicRestriction
import ConjectureE.SheafLift.RealInvariant

/-! # Corestriction and the local invariant

At a finite place restriction is surjective, and multiplies the invariant
by the local degree. The transfer formula for restrictions then identifies
the invariant of corestriction. At real places the invariant is determined
by injectivity and the unique nontrivial element of order two.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.BrauerFibreTrace
namespace ConjectureE.Transfer.CompletionFactors
open ZeroCycle Adelic.Arithmetic Brauer SheafLift.Third
noncomputable section

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 380000

section ChangeField

variable {K E W : Type} [Field K] [CharZero K] [Field E] [CharZero E] [Field W]
    [Algebra K E] [Algebra K W] [Module.Finite K E] [Module.Finite K W]

abbrev corestrict {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    [Module.Finite K E] : FieldBr E →+ FieldBr K :=
  fieldTransfer (algebraMap K E) (RingHom.finite_algebraMap.mpr inferInstance)

theorem corestrict_equiv (e : E ≃ₐ[K] W) (x : FieldBr E) :
    corestrict (K := K) (brauerPullback (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) x) =
      corestrict (K := K) x := by
  let ψ := e.toRingEquiv.toRingHom
  have hf : ψ.Finite := RingHom.Finite.of_surjective ψ e.surjective
  have hd : fieldDegree ψ = 1 := by
    letI : Algebra E W := ψ.toAlgebra
    change fieldDegree (algebraMap E W) = 1
    rw [fieldDegree_algebraMap]
    exact Module.finrank_of_bijective_algebraMap e.bijective
  have h := fieldTransfer_restrict (algebraMap K E) ψ
    (RingHom.finite_algebraMap.mpr inferInstance) hf x
  rw [hd,one_smul,transfer_congr (show ψ.comp (algebraMap K E) = algebraMap K W from e.toAlgHom.comp_algebraMap) _
    (RingHom.finite_algebraMap.mpr inferInstance)] at h
  exact h

end ChangeField

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem real_invariant (v : InfinitePlace F) (hv : v.IsReal)
    (w : InfinitePlace L) (hw : w.IsReal) (x : FieldBr ℝ) :
    canonical F (.real v hv) x = canonical L (.real w hw) x := by
  apply unique_two
  · rw [← map_nsmul,real_two_smul,map_zero]
  · rw [← map_nsmul,real_two_smul,map_zero]
  rw [map_eq_zero_iff _ (canonical_injective _),map_eq_zero_iff _ (canonical_injective _)]

theorem real_corestrict (v : InfinitePlace F) (hv : v.IsReal)
    (w : InfinitePlace L) (hw : w.IsReal) {E : Type} [Field E] [CharZero E]
    [Algebra ℝ E] [Module.Finite ℝ E] (e : E ≃ₐ[ℝ] ℝ) (x : FieldBr E) :
    canonical F (.real v hv) (corestrict (K := ℝ) x) =
      canonical L (.real w hw)
        (brauerPullback (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) x) := by
  rw [← corestrict_equiv e x]
  have h (z : FieldBr ℝ) : corestrict (K := ℝ) z = z :=
    transfer_id (RingHom.Finite.of_surjective _ Function.surjective_id) _
  rw [h,real_invariant v hv w hw]

theorem complex_corestrict (v : Place F) (w : InfinitePlace L) (hw : w.IsComplex)
    {E : Type} [Field E] [Algebra v.FieldAt E] [Module.Finite v.FieldAt E]
    (e : E ≃+* ℂ) (x : FieldBr E) :
    canonical F v (corestrict (K := v.FieldAt) x) =
      canonical L (.complex w hw) (brauerPullback (Spec.map (CommRingCat.ofHom e.toRingHom)) x) := by
  haveI : IsAlgClosed E := IsAlgClosed.of_ringEquiv ℂ E e.symm
  rw [fieldBr_zero _ x,map_zero,map_zero,map_zero,map_zero]

open FinitePlaces renaming Completion → CompAt
attribute [local instance high] FinitePlaces.nontriviallyNormed

theorem finite_invariant (v : FinitePlace F) (x : FieldBr (CompAt v)) :
    canonical F (.finite v) x = invAt v x := by
  let a := SheafLift.FieldCohomology.continuousEquiv (CompAt v) x
  have he : ClassFieldTheory.Brauer.restrict (RingHom.id (CompAt v)) a = a :=
    DFunLike.congr_fun ClassFieldTheory.Brauer.restrict_id a
  exact congrArg (ClassFieldTheory.Brauer.finitePlaceBrauerInvariantEquiv F v.maximalIdeal) he

theorem finite_corestrict (v : FinitePlace F) (w : FinitePlace L)
    [Algebra (CompAt v) (CompAt w)] [Module.Finite (CompAt v) (CompAt w)]
    (hc : Continuous (algebraMap (CompAt v) (CompAt w))) (x : FieldBr (CompAt w)) :
    canonical F (.finite v) (corestrict (K := CompAt v) x) = canonical L (.finite w) x := by
  rw [finite_invariant,finite_invariant]
  obtain ⟨y,rfl⟩ := adic_surj v w hc x
  have h := fieldTransfer_pullback (algebraMap (CompAt v) (CompAt w))
    (RingHom.finite_algebraMap.mpr inferInstance) y
  change corestrict (K := CompAt v) _ =
    fieldDegree (algebraMap (CompAt v) (CompAt w)) • y at h
  rw [h,fieldDegree_algebraMap,map_nsmul,inv_restrict v w hc]

end
end ConjectureE.Transfer.CompletionFactors
