import ConjectureE.GeometricCohomology.Restriction.UniversalCoefficient
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Changes of coefficients with finitely generated kernel -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

/-- Any abelian group can be used as an additive subgroup of the
coefficient ring of a singular cochain, via the square-zero extension. -/
theorem coefficient_embedding (M : Type) [AddCommGroup M] [inst : Module ℤ M] :
    ∃ (R : Type) (_ : CommRing R) (i : M →ₗ[ℤ] R), Function.Injective i := by
  cases Subsingleton.elim (AddCommGroup.toIntModule M) inst
  letI : Module ℤᵐᵒᵖ M := Module.compHom M
    ((RingHom.id ℤ).fromOpposite fun x y => Commute.all _ _)
  letI : IsCentralScalar ℤ M := ⟨fun _ _ => rfl⟩
  let R := TrivSqZeroExt ℤ M
  refine ⟨R,inferInstance,?_,?_⟩
  · exact TrivSqZeroExt.inrHom ℤ M
  exact TrivSqZeroExt.inr_injective

theorem finite_kernel_comp {P : Type} [CommRing P] {f : K →ₗ[ℤ] L} {g : L →ₗ[ℤ] P}
    (hf : (LinearMap.ker f).FG) (hg : (LinearMap.ker g).FG) :
    (LinearMap.ker (g.comp f)).FG := by
  apply Submodule.fg_of_fg_map_of_fg_inf_ker f
  · apply hg.of_le
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  exact hf.of_le inf_le_right

/-- Kill one specified coefficient by an additive map with cyclic kernel. -/
theorem kill_coefficient (x : K) :
    ∃ (R : Type) (_ : CommRing R) (f : K →ₗ[ℤ] R), (LinearMap.ker f).FG ∧ f x = 0 := by
  let S := Submodule.span ℤ ({x} : Set K)
  obtain ⟨R,_,i,hi⟩ := coefficient_embedding (K ⧸ S)
  refine ⟨R,inferInstance,i.comp S.mkQ,?_,?_⟩
  · rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hi),Submodule.ker_mkQ]
    exact Submodule.fg_span_singleton x
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero S |>.mpr
    (Submodule.subset_span (Set.mem_singleton x)),map_zero]

end
end ConjectureE.GeometricCohomology.Lefschetz
