import Transfer.WeilInterpolation
import Transfer.WeilRational

/-!
# From a relative norm of finite flat families to the norm on Chow groups

`RelativeNorm` describes the fibres of an integral moving family after
adding an effective constant cycle. The theorem `relativeNorm` in
`WeilNorm.lean` supplies this construction.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ProjectiveWeil
open scoped Polynomial
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MvPolynomial.gradedAlgebra

open ZeroCycle (effective)
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)

/-- Represent all the norm fibres by one finite free algebra over k[T]. The
total space of the new family need not be a domain or even reduced. -/
def RelativeNorm : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra K[X] A]
    [Module.Finite K[X] A] [Module.Free K[X] A]
    (g : Spec (.of A) ⟶ X) (hg : g ≫ p = Family.base K A)
    (c : ZeroCycle X), c ∈ effective X →
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k[X] B)
      (_ : Module.Finite k[X] B) (_ : Module.Free k[X] B)
      (u : Spec (.of B) ⟶ gluedScheme b p (i := j)) (hu : u ≫ W = Family.base k B),
      ∀ t : k, transfer b p j (Family.fiber p g hg (algebraMap k K t) + c) = Family.fiber W u hu t

variable (h : RelativeNorm b p j)
attribute [local instance] Family.line_ft Family.parameter_finite Family.parameter_flat

include h in
theorem transfer_fibres {A : Type} [CommRing A] [IsDomain A] [Algebra K[X] A]
    [Module.Finite K[X] A] [Module.Free K[X] A]
    (g : Spec (.of A) ⟶ X) (hg : g ≫ p = Family.base K A)
    (c : ZeroCycle X) :
    CH0.mk W (transfer b p j (Family.fiber p g hg 0 + c)) =
      CH0.mk W (transfer b p j (Family.fiber p g hg 1 + c)) := by
  apply (projective (Ω := AlgebraicClosure k) b p j).interpolate (CH0.mk W)
  intro w hw
  obtain ⟨B,_,_,_,_,u,hu,eq⟩ := h A g hg w hw
  haveI := Family.map_ft W u hu
  letI := LocallyOfFiniteType.jacobsonSpace W
  have h₀ := eq 0
  have h₁ := eq 1
  rw [map_zero] at h₀
  rw [map_one] at h₁
  change CH0.mk W (transfer b p j _) = CH0.mk W (transfer b p j _)
  rw [h₀,h₁,Family.fiber_eq_push_pull,Family.fiber_eq_push_pull]
  exact Family.flat_fiber_eq (Family.parameter k B) W u hu

include h in
theorem transfer_relation {z : ZeroCycle X} (hz : z ∈ relations p) (c : ZeroCycle X) :
    CH0.mk W (transfer b p j (z + c)) = CH0.mk W (transfer b p j c) := by
  induction hz using AddSubgroup.closure_induction generalizing c with
  | mem _ h₁ =>
    change FiberDifference p _ at h₁
    cases h₁ with
    | mk A g hg =>
      have e := transfer_fibres b p j h g hg (c - Family.fiber p g hg 1)
      rw [add_sub_cancel] at e
      convert e using 3
      abel
  | zero => rw [zero_add]
  | add z w _ _ hz hw => rw [add_assoc,hz,hw]
  | neg z _ hz =>
    have e := hz (-z + c)
    rw [add_neg_cancel_left] at e
    exact e.symm

/-- The non-additive norm on the genuine quotient follows from the
geometric assertion on finite flat families. -/
def chow (h : RelativeNorm b p j) : CH0 p → CH0 W :=
  Quotient.lift (fun z => CH0.mk W (transfer b p j z)) (by
    intro x y he
    have hz : x - y ∈ relations p := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound he)
    simpa only [sub_add_cancel] using transfer_relation b p j h hz y)

theorem chow_mk (z : ZeroCycle X) :
    chow b p j h (CH0.mk p z) = CH0.mk W (transfer b p j z) := rfl

theorem degree_chow (x : CH0 p) :
    CH0.degree W (chow b p j h x) = CH0.degree p x ^ Module.finrank k K := by
  obtain ⟨z,rfl⟩ := CH0.mk_surjective p x
  exact degree_transfer b p j z

theorem chow_congr (x y : CH0 p) (n : ℕ) :
    ∃ c : CH0 W, chow b p j h (x + n • y) - chow b p j h x = n • c := by
  obtain ⟨z,rfl⟩ := CH0.mk_surjective p x
  obtain ⟨w,rfl⟩ := CH0.mk_surjective p y
  obtain ⟨v,hv⟩ := transfer_congr b p j z w n
  exact ⟨CH0.mk W v,by rw [← map_nsmul,← map_add,chow_mk,chow_mk,← map_sub,hv,map_nsmul]⟩

theorem chow_rational (x : RationalPoint p) :
    chow b p j h (RationalPoint.cls p x) = RationalPoint.cls W (rational b p j x) :=
  congrArg (CH0.mk W) (transfer_section b p j x)

end ConjectureE.Transfer.Weil
