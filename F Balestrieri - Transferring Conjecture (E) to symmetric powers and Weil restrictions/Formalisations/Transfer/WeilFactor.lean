import Transfer.WeilBaseChange

/-! # Geometric multiplicities of the norm on one tensor factor -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil
open ConjectureE.Weil
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L F Ω : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [IsAlgClosure L Ω]
  [Field F] [Algebra K F] [Algebra L F]
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]

omit [CharZero L] [IsAlgClosed Ω] in
theorem pull_value (z : ZeroCycle X) (a : F →ₐ[L] Ω)
    (w : OverHom (fieldMap a) (ZeroCycle.structureMap F p)) :
    value (ZeroCycle.baseChange F p z) w.val = value z (w.val ≫ ZeroCycle.projection F p) := by
  letI : Algebra F Ω := a.toRingHom.toAlgebra
  haveI : IsScalarTower L F Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  haveI : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := L) F
  exact value_baseChange (Ω := Ω) (L := F) p z w

variable [Module.Finite L F] [CharZero F] {υ τ : Type} [Fintype υ] [DecidableEq υ]
  (c : Module.Basis υ L F)
  (u : ZeroCycle.extended F p ⟶ Proj (MvPolynomial.homogeneousSubmodule τ F))
  [IsClosedImmersion u]

theorem component_value (z : ZeroCycle X)
    (w : ∀ a : F →ₐ[L] Ω, OverHom (fieldMap a) (ZeroCycle.structureMap F p)) :
    value (transfer c (ZeroCycle.structureMap F p) u (ZeroCycle.baseChange F p z))
      ((tuple c (ZeroCycle.structureMap F p) u).symm w).val =
      ∏ a : F →ₐ[L] Ω, value z ((w a).val ≫ ZeroCycle.projection F p) := by
  rw [value_transfer,Equiv.apply_symm_apply]
  exact Finset.prod_congr rfl fun a _ => pull_value p z a (w a)

end ConjectureE.Transfer.Weil
