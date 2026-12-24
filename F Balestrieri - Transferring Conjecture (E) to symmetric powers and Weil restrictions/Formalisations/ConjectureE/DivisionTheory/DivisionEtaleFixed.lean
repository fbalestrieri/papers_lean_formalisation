import ConjectureE.DivisionTheory.DivisionEtaleDifferential
import ConjectureE.ComparisonTheory.DerivativeLift

/-! # Purity for a fixed subextension of a Galois function field -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L]
local notation "S₀" => integralClosure R L

variable [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K] [IsGalois K L]
    [CharZero k] [Algebra k R] [Algebra.FiniteType k R]
open GeometricCohomology.Lefschetz ComparisonTheory.Branch IntermediateField

theorem lifts_from_fixed (H : Subgroup (Gal(L/K)))
    (h : ∀ (q : Ideal S₀) [q.IsPrime], q.height = 1 → Inertia H q) :
    ExtendsDerivations k (algebraMap R (integralClosure R (fixedField H))) := by
  intro δ
  let F := fixedField H
  haveI : IsScalarTower R F L := .to₁₃₄ _ K _ _
  letI : Algebra k K := Algebra.compHom K (algebraMap k R)
  haveI : IsScalarTower k R K := .of_algebraMap_eq fun _ => rfl
  letI : Algebra k F := Algebra.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K F := .of_algebraMap_eq fun _ => rfl
  letI : Algebra k L := Algebra.compHom L (algebraMap k F)
  haveI : IsScalarTower k F L := .of_algebraMap_eq fun _ => rfl
  haveI := Algebra.charZero_of_charZero k K
  haveI := Algebra.charZero_of_charZero k F
  haveI : Algebra.FormallyEtale K F := .of_isSeparable K F
  haveI : Algebra.FormallyEtale F L := .of_isSeparable F L
  obtain ⟨dK,hdK⟩ := lift_local (S := K) R⁰ δ
  obtain ⟨dF,hdF⟩ := lift_etale (S := F) dK
  obtain ⟨D,hD⟩ := lift_etale (S := L) dF
  have he (r : R) : dF (algebraMap R F r) = algebraMap R F (δ r) := by
    rw [IsScalarTower.algebraMap_apply R K F,hdF,hdK,← IsScalarTower.algebraMap_apply]
  have hi (r : R) : IsIntegral R (D (algebraMap R L r)) := by
    rw [IsScalarTower.algebraMap_apply R F L,hD,he,← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  have ht (x : F) (hx : IsIntegral R x) : IsIntegral R (dF x) := by
    apply IsIntegral.tower_bot (algebraMap F L).injective
    rw [← hD]
    have hm : IsIntegral R (algebraMap F L x) :=
      hx.map (IsScalarTower.toAlgHom R F L)
    refine derivative_global D hi H h ⟨_,hm⟩ (fun σ hσ => ?_)
    exact Subtype.ext ((IntermediateField.mem_fixedField_iff H x.val).mp x.property σ hσ)
  let d : integralClosure R F →+ integralClosure R F :=
    { toFun := fun x => ⟨dF x.val,ht _ x.property⟩
      map_zero' := Subtype.ext (map_zero dF)
      map_add' := fun x y => Subtype.ext (map_add dF x.val y.val) }
  refine ⟨d,fun x y => ?_,fun r => Subtype.ext (he r)⟩
  exact Subtype.ext (by simpa only [smul_eq_mul] using dF.leibniz x.val y.val)

end
end ConjectureE.DivisionTheory.Division
