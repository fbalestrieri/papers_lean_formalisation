import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import ConjectureE.SheafLift.FieldRestriction

/-! # Finite Galois cohomology inside the étale Brauer group -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

open groupCohomology
attribute [local instance] field_etale
attribute [local instance high] Rep.hV2

variable {k K l L : Type} [Field k] [Field K] [Field l] [Field L]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    [Algebra l L] [FiniteDimensional l L] [IsGalois l L]

namespace FieldCohomology

abbrev Z (k K : Type) [Field k] [Field K] [Algebra k K] :=
  cocycles₂ (Rep.ofAlgebraAutOnUnits k K)

abbrev H (k K : Type) [Field k] [Field K] [Algebra k K] :=
  H2 (Rep.ofAlgebraAutOnUnits k K)

/-- The multiplicative factor set of a group cocycle with unit coefficients. -/
def factor (z : Z k K) (g j : Gal(K/k)) : Kˣ :=
  Additive.toMul (z (g,j))

omit [FiniteDimensional k K] [IsGalois k K] in
theorem factor_cocycle (z : Z k K) : Tsen.Cocycle (factor z) := by
  intro g h j
  have E := (mem_cocycles₂_iff (A := Rep.ofAlgebraAutOnUnits k K) _).mp z.property g h j
  rw [add_comm] at E
  exact congrArg (fun x : Additive Kˣ => (Additive.toMul x).val) E.symm

def asCocycle {c : Gal(K/k) → Gal(K/k) → Kˣ} (hc : Tsen.Cocycle c) : Z k K :=
  ⟨fun p => Additive.ofMul (c p.1 p.2), by
    refine (mem_cocycles₂_iff (A := Rep.ofAlgebraAutOnUnits k K) _).mpr ?_
    intro g h j
    rw [add_comm]
    exact Additive.toMul.injective (Units.ext (hc g h j).symm)⟩

omit [FiniteDimensional k K] [IsGalois k K] in
theorem split_iff (z : Z k K) :
    Tsen.Split (factor z) ↔ ⇑z ∈ coboundaries₂ (Rep.ofAlgebraAutOnUnits k K) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun g => Additive.ofMul (b g),?_⟩
    funext ⟨g,h⟩
    rw [d₁₂_hom_apply,sub_add_eq_add_sub,sub_eq_iff_eq_add]
    exact Additive.toMul.injective (Units.ext (hb g h))
  rintro ⟨b,hb⟩
  refine ⟨fun g => Additive.toMul (b g),fun g h => ?_⟩
  have E := congrFun hb (g,h)
  rw [d₁₂_hom_apply,sub_add_eq_add_sub,sub_eq_iff_eq_add] at E
  exact congrArg (fun x : Additive Kˣ => (Additive.toMul x).val) E

theorem eq_iff {z w : Z k K} {a b : Brauer (space k)}
    (ha : FieldDefect a.val (factor z)) (hb : FieldDefect b.val (factor w)) :
    a = b ↔ H2π _ z = H2π _ w := by
  rw [Subtype.ext_iff,ha.eq_iff hb,H2π_eq_iff]
  exact split_iff (z - w)

theorem represents (x : H k K) :
    ∃ a : Brauer (space k), ∀ z : Z k K, H2π _ z = x → FieldDefect a.val (factor z) := by
  induction x using H2_induction_on with
  | _ w =>
    obtain ⟨b,hb⟩ := realize_brauer_defect (factor_cocycle w)
    refine ⟨b,fun z e => ?_⟩
    obtain ⟨a,ha⟩ := realize_brauer_defect (factor_cocycle z)
    rwa [← (eq_iff (a := a) (b := b) ha hb).mpr e]

/-- The comparison at one finite Galois level. -/
def toBrauer (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] : H k K →+ Brauer (space k) :=
  AddMonoidHom.mk' (fun x => (represents x).choose) (by
    intro x y
    induction x using H2_induction_on with
    | _ z =>
      induction y using H2_induction_on with
      | _ w =>
        apply Subtype.ext
        exact ((represents _).choose_spec (z+w) (map_add (H2π (Rep.ofAlgebraAutOnUnits k K)).hom z w)).unique
          (((represents _).choose_spec z rfl).mul ((represents _).choose_spec w rfl)))

theorem defect (z : Z k K) : FieldDefect (toBrauer k K (H2π _ z)).val (factor z) :=
  (represents _).choose_spec z rfl

theorem injective (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] : Function.Injective (toBrauer k K) := by
  intro x y
  induction x using H2_induction_on with
  | _ z =>
    induction y using H2_induction_on with
    | _ w =>
      exact (eq_iff (a := toBrauer k K (H2π _ z)) (b := toBrauer k K (H2π _ w))
        (defect z) (defect w)).mp

theorem exists_level (a : Brauer (space k)) (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [IsGalois k Ω] :
    ∃ (E : FiniteGaloisIntermediateField k Ω) (x : H k E), toBrauer k E x = a := by
  obtain ⟨E,c,h⟩ := field_defect_exists a.val Ω
  exact ⟨E,H2π _ (asCocycle h.cocycle),Subtype.ext ((defect (asCocycle h.cocycle)).unique h)⟩

theorem baseChange (x : H k K) (f : k →+* l) (i : K →+* L)
    (φ : Gal(L/l) →* Gal(K/k))
    (hi : ∀ t, i (algebraMap k K t) = algebraMap l L (f t))
    (e : ∀ g t, i (φ g t) = g (i t))
    (ψ : Rep.res φ (Rep.ofAlgebraAutOnUnits k K) ⟶ Rep.ofAlgebraAutOnUnits l L)
    (hψ : ∀ t : Additive Kˣ,
      Additive.toMul (ψ.hom t) = Units.map i.toMonoidHom (Additive.toMul t)) :
    toBrauer l L (groupCohomology.map φ ψ 2 x) =
      brauerPullback (spec f) (toBrauer k K x) := by
  induction x using H2_induction_on with
  | _ z =>
    rw [H2π_comp_map_apply]
    apply Subtype.ext
    apply (defect _).unique
    have H := (defect z).baseChange f i φ hi e
    have eq : factor (mapCocycles₂ φ ψ z) =
        (fun g j => Units.map i.toMonoidHom (factor z (φ g) (φ j))) := by
      funext g j
      exact hψ (z (φ g,φ j))
    rw [eq]
    exact H

end FieldCohomology

end
end ConjectureE.SheafLift
