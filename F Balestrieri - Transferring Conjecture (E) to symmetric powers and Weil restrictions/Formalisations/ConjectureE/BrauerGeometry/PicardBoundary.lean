import ConjectureE.BrauerGeometry.PicardOrders
import ConjectureE.GeometricCohomology.PrimeOrder

/-! # Finite generation for the kernel of restriction to an open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

section Group

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

theorem finite_relation [Module.Finite ℤ N] (R : M → N → Prop) (hz : ∀ x, ∃ d, R x d)
    (hsub : ∀ {x y a b}, R x a → R y b → R (x-y) (a-b))
    (hvanish : ∀ x, R x 0 → x = 0) : Module.Finite ℤ M := by
  have h₀ : R 0 0 := by
    obtain ⟨d,h⟩ := hz 0
    simpa using hsub h h
  have hneg : ∀ {x a}, R x a → R (-x) (-a) := fun h => by simpa using hsub h₀ h
  let E : AddSubgroup (M × N) := {
    carrier := {u | R u.1 u.2}
    zero_mem' := h₀
    add_mem' := fun {x y} h g => by
      change R (x.1 + y.1) (x.2 + y.2)
      simpa using hsub h (hneg g)
    neg_mem' := fun h => hneg h }
  let e : E →+ N := (AddMonoidHom.snd M N).comp E.subtype
  let h : E →+ M := (AddMonoidHom.fst M N).comp E.subtype
  have he : Function.Injective e := by
    intro x y he
    change x.val.2 = y.val.2 at he
    have hu : R (x.val.1 - y.val.1) (x.val.2 - y.val.2) := hsub x.property y.property
    rw [he,sub_self] at hu
    exact Subtype.ext (Prod.ext (sub_eq_zero.mp (hvanish _ hu)) he)
  have hh : Function.Surjective h := by
    intro x
    obtain ⟨d,hd⟩ := hz x
    exact ⟨⟨(x,d),hd⟩,rfl⟩
  haveI := Module.Finite.of_injective e.toIntLinearMap he
  exact Module.Finite.of_surjective h.toIntLinearMap hh

theorem finite_by_test [Module.Finite ℤ N] (a : M →+ N) (b : M →+ P)
    [Module.Finite ℤ b.ker] (h : ∀ x, a x = 0 → b x = 0) : Module.Finite ℤ M := by
  let A := a.toIntLinearMap
  let B := b.toIntLinearMap
  haveI : Module.Finite ℤ (LinearMap.ker B) := ‹Module.Finite ℤ b.ker›
  have hle : LinearMap.ker A ≤ LinearMap.ker B := fun x hx => h x hx
  haveI := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  haveI := Module.Finite.of_injective A.quotKerEquivRange.toLinearMap A.quotKerEquivRange.injective
  exact Module.Finite.of_submodule_quotient (LinearMap.ker A)

end Group

/-- Only boundary divisors contribute to the kernel, even when the complement
has components of higher codimension. -/
theorem supported_finite [IsIntegral Y] [NoetherianSpace Y]
    [∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t)]
    (j : X ⟶ Y) [IsOpenImmersion j] [Nonempty X] :
    Module.Finite ℤ (cohomologicalPullback j 1).ker := by
  haveI := finite_boundary j
  letI := Fintype.ofFinite (Boundary j)
  choose π hπ using fun t : Boundary j => t.property.1.uniformizer
  exact finite_relation (fun x d => Orders j π x.val d)
    (fun x => orders_exist hπ x.property)
    (fun h g => h.sub g) (fun x h => Subtype.ext h.vanish)

end
end ConjectureE.BrauerGeometry.Picard
