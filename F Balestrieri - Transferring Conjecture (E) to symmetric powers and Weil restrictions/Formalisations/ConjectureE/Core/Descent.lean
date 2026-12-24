import ConjectureE.Adelic.SurfacePush
import ConjectureE.Core.Passage

/-!
# Descent to the quotient

Exact generator tests for the two descent statements. The complex place
has trivial target. For other places we isolate base change on families.
-/

open AlgebraicGeometry CategoryTheory NumberField
open scoped Polynomial
noncomputable section

namespace ConjectureE

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) [IsProper p]

theorem descends_iff_fibers {G : Type*} [AddCommGroup G] (φ : ZeroCycle X →+ G) :
    relations p ≤ φ.ker ↔
      ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra K[X] A]
        [Module.Finite K[X] A] [Module.Free K[X] A]
        (g : Spec (.of A) ⟶ X) (hg : g ≫ p = Family.base K A),
        φ (Family.fiber p g hg 0) = φ (Family.fiber p g hg 1) := by
  constructor
  · intro h A _ _ _ _ _ g hg
    have hz := h (AddSubgroup.subset_closure (k := {z | FiberDifference p z})
      (FiberDifference.mk (p := p) A g hg))
    rwa [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hz
  · intro h
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change FiberDifference p z at hz
    cases hz with
    | mk A g hg =>
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, h A g hg, sub_self]

namespace CH0

open ZeroCycle

variable (L : Type u) [Field L] [Algebra K L]

def RestrictionDescends : Prop :=
  relations p ≤ ((mk (structureMap L p)).comp (baseChange L p)).ker

def restrict (h : RestrictionDescends p L) : CH0 p →+ CH0 (structureMap L p) :=
  QuotientAddGroup.lift _ ((mk _).comp (baseChange L p)) h

theorem degree_restrict (h : RestrictionDescends p L) (z : CH0 p) :
    degree (structureMap L p) (restrict p L h z) = degree p z := by
  obtain ⟨z, rfl⟩ := mk_surjective p z
  exact degree_baseChange L p z

theorem restriction_iff :
    RestrictionDescends p L ↔
      ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra K[X] A]
        [Module.Finite K[X] A] [Module.Free K[X] A]
        (g : Spec (.of A) ⟶ X) (hg : g ≫ p = Family.base K A),
        mk (structureMap L p) (baseChange L p (Family.fiber p g hg 0)) =
        mk (structureMap L p) (baseChange L p (Family.fiber p g hg 1)) :=
  descends_iff_fibers p ((mk _).comp (baseChange L p))

theorem transfer_iff [Module.Finite K L] :
    NormDescends p L ↔
      ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra L[X] A]
        [Module.Finite L[X] A] [Module.Free L[X] A]
        (g : Spec (.of A) ⟶ extended L p) (hg : g ≫ structureMap L p = Family.base L A),
        mk p (norm L p (Family.fiber (structureMap L p) g hg 0)) =
        mk p (norm L p (Family.fiber (structureMap L p) g hg 1)) :=
  descends_iff_fibers _ ((mk p).comp (norm L p))

end CH0

namespace Adelic

variable {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}}
    (q : Y ⟶ Spec (.of k)) [IsProper q]

theorem complex_zero (v : InfinitePlace k) (h : v.IsComplex) (z : ZeroCycle Y) :
    cycleLoc q (.complex v h) z = 0 := rfl

theorem descends_of_restriction
    (rest : ∀ v : Place k, v.isFin ∨ v.isReal → CH0.RestrictionDescends q v.FieldAt) :
    RespectsRelations q := by
  intro v z hz
  by_cases hv : v.isFin ∨ v.isReal
  · have h := (rest v hv) hz
    rw [AddMonoidHom.mem_ker] at h
    rw [AddMonoidHom.mem_ker, cycleLoc, AddMonoidHom.comp_apply, h, map_zero]
  · cases v with
    | finite => exact (hv (Or.inl trivial)).elim
    | real => exact (hv (Or.inr trivial)).elim
    | complex v h => exact AddMonoidHom.mem_ker.mpr (complex_zero q v h z)

end Adelic
end ConjectureE
