import ConjectureEGeometry.PrincipalBaseChangeBranches
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Data.ENat.BigOperators

/-! # The Euler characteristic of one parameter

The kernel and cokernel of scalar multiplication by a regular parameter
on a finite module over a one-dimensional noetherian ring have finite
length. Their difference also records the contribution of embedded primes.
-/
open LinearMap
namespace ConjectureEGeometry.PrincipalBaseChange
noncomputable section
universe u v
variable (R : Type u) [CommRing R] (t : R) (M : Type v) [AddCommGroup M] [Module R M]

def parameterEuler : ℤ :=
  ((Module.length R (M ⧸ range (times t M))).toNat : ℤ) - ((Module.length R (ker (times t M))).toNat : ℤ)

private theorem finiteLength_annihilated [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Module.Finite R M]
    (ht : t ∈ nonZeroDivisors R) (ann : ∀ x : M, t • x = 0) : IsFiniteLength R M := by
  classical
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R M
  let I := Ideal.span ({t} : Set R)
  let N := Submodule.pi Set.univ (fun _ : Fin n => I)
  have desc : N ≤ ker f := by
    intro z hz
    choose w hw using fun i => Ideal.mem_span_singleton.mp (hz i (Set.mem_univ _))
    have eq : z = t • w := funext hw
    rw [mem_ker, eq, map_smul, ann]
  let q := N.liftQ f desc
  have surj : Function.Surjective q := fun z => by obtain ⟨v,rfl⟩ := hf z; exact ⟨N.mkQ v,rfl⟩
  apply IsFiniteLength.of_surjective (f := q) _ surj
  let e := Submodule.quotientPi (fun _ : Fin n => I)
  apply IsFiniteLength.of_injective (f := e.toLinearMap) _ e.injective
  apply Module.length_ne_top_iff.mp
  rw [Module.length_pi_of_fintype]
  apply ENat.sum_ne_top.mpr
  exact fun _ _ => Ring.ord_ne_top ht

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Module.Finite R M]

theorem parameterKernel_finiteLength (ht : t ∈ nonZeroDivisors R) : IsFiniteLength R (ker (times t M)) :=
  finiteLength_annihilated R t _ ht fun x => Subtype.ext x.property

theorem parameterCokernel_finiteLength (ht : t ∈ nonZeroDivisors R) : IsFiniteLength R (M ⧸ range (times t M)) := by
  apply finiteLength_annihilated R t _ ht
  intro x
  obtain ⟨m,rfl⟩ := (range (times t M)).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m,rfl⟩

end
end ConjectureEGeometry.PrincipalBaseChange
