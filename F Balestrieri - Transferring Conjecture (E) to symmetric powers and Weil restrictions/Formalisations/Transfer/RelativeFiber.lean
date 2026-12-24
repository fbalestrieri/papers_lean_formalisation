import Transfer.RelativeMass

/-! Geometric evaluation of a moving zero-cycle.
A cartesian fibre over an arbitrary algebraically closed extension
computes its multiplicity by summing the lengths over the given point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.FlatCurvePullback ConjectureEGeometry.EtaleCurvePullback
open ConjectureE.ZeroCycle
open scoped Polynomial
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

open ConjectureE.Family
attribute [local instance] line_ft parameter_finite parameter_flat at_closed
  ZeroCycle.finite_over_base

variable {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}

namespace Moving

variable {Ω : Type} [Field Ω] [Algebra K Ω]
  (A : Moving p) (t : K) (u : Z ⟶ A.obj) (r : Z ⟶ Spec (.of Ω))

local notation "d₁" => A.f ≫ lineBase K
local notation "j₁" => atMap (algebraMap K Ω t) ≫ Iso.hom (lineIso K Ω)

theorem fiber_square (sq : IsPullback u r A.f (toBase K Ω ≫ atMap t)) :
    ∃ i : Z ⟶ extended Ω (d₁),
      i ≫ projection Ω (d₁) = u ∧ i ≫ ZeroCycle.structureMap Ω (d₁) = r ∧
      IsPullback r i (j₁) (Family.scalarMap Ω A.f) := by
  have he : u ≫ (d₁) = r ≫ toBase K Ω := by
    rw [← Category.assoc, sq.w, Category.assoc, Category.assoc, at_base, Category.comp_id]
  let i : Z ⟶ extended Ω (d₁) := pullback.lift u r he
  have hf : i ≫ projection Ω (d₁) = u := pullback.lift_fst _ _ _
  have hs : i ≫ ZeroCycle.structureMap Ω (d₁) = r := pullback.lift_snd _ _ _
  have h₁ : (j₁) ≫ projection Ω (lineBase K) = toBase K Ω ≫ atMap t := by
    rw [Category.assoc, lineIso_fst, (at_cartesian K Ω t).w]
  have h₂ : (j₁) ≫ ZeroCycle.structureMap Ω (lineBase K) = 𝟙 _ := by
    rw [Category.assoc, lineIso_snd, at_base]
  refine ⟨i, hf, hs, IsPullback.of_bot ?_ ?_ (extendMap_square Ω (d₁) _ A.f rfl)⟩
  · rw [hf, h₁]
    exact sq.flip
  · apply pullback.hom_ext
    · change _ ≫ projection Ω (lineBase K) = _ ≫ projection Ω (lineBase K)
      rw [Category.assoc, h₁, Category.assoc, extendMap_fst, ← Category.assoc i, hf, sq.w]
    · change _ ≫ ZeroCycle.structureMap Ω (lineBase K) =
        _ ≫ ZeroCycle.structureMap Ω (lineBase K)
      rw [Category.assoc, h₂, Category.comp_id, Category.assoc, extendMap_snd, hs]

attribute [local instance] Family.scalar_finite

variable [CharZero K] [IsProper p] [IsFinite r]

theorem fiber_cycle (sq : IsPullback u r A.f (toBase K Ω ≫ atMap t)) :
    ∃ g : Z ⟶ extended Ω p, ∃ _ : LocallyOfFiniteType g,
      letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycle.structureMap Ω p)
      g ≫ projection Ω p = u ≫ A.g ∧ g ≫ ZeroCycle.structureMap Ω p = r ∧
      baseChange Ω p (A.out t) = push g (pullCycles r (point (specPoint Ω))) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycle.structureMap Ω p)
  letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycle.structureMap Ω (d₁))
  letI := extendMap_ft Ω (d₁) p A.g A.comm
  obtain ⟨i, hi, hs, hc⟩ := fiber_square A t u r sq
  letI : IsClosedImmersion i := MorphismProperty.of_isPullback hc inferInstance
  refine ⟨i ≫ extendMap Ω (d₁) p A.g A.comm, inferInstance, ?_, ?_, ?_⟩
  · rw [Category.assoc, extendMap_fst, ← Category.assoc, hi]
  · rw [Category.assoc, extendMap_snd, hs]
  · have h : baseChange Ω (lineBase K) (atCycle t) =
        ZeroCycles.pushforward (j₁) (point (specPoint Ω)) := by
      rw [baseChange_atCycle, ZeroCycles.pushforward_comp]
      rfl
    rw [out, baseChange_push_ft Ω (d₁) p A.g A.comm,
      Family.baseChange_pull, h, pull_closed_push _ _ _ _ hc, push_comp, push_eq_pushforward i]

open Classical in
theorem value_out [IsAlgClosed Ω] (sq : IsPullback u r A.f (toBase K Ω ≫ atMap t))
    (y : Points p Ω) :
    value (A.out t) y.val =
      mass r (fun a => if a ≫ u ≫ A.g = y.val then 1 else 0) := by
  letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycle.structureMap Ω p)
  obtain ⟨g, hg, hf, hs, hc⟩ := A.fiber_cycle t u r sq
  let b : Points (ZeroCycle.structureMap Ω p) Ω :=
    ⟨pullback.lift y.val (𝟙 _) (by rw [y.property, Category.id_comp]),
      (pullback.lift_snd _ _ _).trans (toBase_self Ω).symm⟩
  have hb : b.val ≫ projection Ω p = y.val := pullback.lift_fst _ _ _
  have he := value_baseChange p (A.out t) b
  rw [hb, hc, ← weighted_indicator, weighted_push r _ _ hs] at he
  refine he.symm.trans (mass_ext r ?_)
  intro a
  have h : a.val ≫ g = b.val ↔ a.val ≫ u ≫ A.g = y.val := by
    constructor
    · intro e
      rw [← hf, ← Category.assoc, e, hb]
    · intro e
      apply pullback.hom_ext
      · change _ ≫ projection Ω p = _ ≫ projection Ω p
        rw [Category.assoc, hf, hb, e]
      · change _ ≫ ZeroCycle.structureMap Ω p = _ ≫ ZeroCycle.structureMap Ω p
        rw [Category.assoc, hs, a.property, b.property]
  exact if_congr h rfl rfl

end Moving
end ConjectureE.Transfer.Weil.Relative
