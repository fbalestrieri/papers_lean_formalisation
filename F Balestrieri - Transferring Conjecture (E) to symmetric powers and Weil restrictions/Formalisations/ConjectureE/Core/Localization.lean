import ConjectureE.Family.FlatFamily
import ConjectureE.Family.LineBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

/-!
# Localisation on Chow groups

Scalar extension carries each of the original integral-family relations
to the relation of a finite flat family. Applying the component formula
over the new field proves descent for every characteristic-zero extension.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.FlatCurvePullback
open scoped Polynomial
noncomputable section

namespace ConjectureE
open ZeroCycle
universe u

variable {K : Type u} [Field K] [CharZero K] (L : Type u) [Field L] [Algebra K L]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p]

namespace Family
attribute [local instance] line_ft parameter_finite parameter_flat scalar_finite scalar_flat

variable {A : Type u} [CommRing A] [Algebra K[X] A] [Module.Finite K[X] A]
    [Module.Free K[X] A] (g : Spec (.of A) ⟶ X) (hg : g ≫ p = base K A)

theorem baseChange_fiber (t : K) :
    letI := LocallyOfFiniteType.jacobsonSpace (structureMap L p)
    letI := extendMap_ft L (parameter K A ≫ lineBase K) p g hg
    baseChange L p (fiber p g hg t) =
      push (extendMap L (parameter K A ≫ lineBase K) p g hg)
        (pullCycles (scalarParameter L (parameter K A)) (atCycle (algebraMap K L t))) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L p)
  letI := map_ft p g hg
  rw [fiber_eq_push_pull, baseChange_push_ft L (parameter K A ≫ lineBase K) p g hg,
    baseChange_parameter_fiber]

theorem baseChange_fiber_eq :
    CH0.mk (structureMap L p) (baseChange L p (fiber p g hg 0)) =
      CH0.mk (structureMap L p) (baseChange L p (fiber p g hg 1)) := by
  let f := parameter K A
  let a := extendMap L (f ≫ lineBase K) p g hg
  letI := extendMap_ft L (f ≫ lineBase K) p g hg
  have ha : a ≫ structureMap L p = scalarParameter L f ≫ lineBase L :=
    (extendMap_snd L (f ≫ lineBase K) p g hg).trans (scalarParameter_base L f).symm
  rw [baseChange_fiber, baseChange_fiber, map_zero, map_one]
  exact flat_fiber_eq (scalarParameter L f) (structureMap L p) a ha

end Family

namespace CH0

theorem restrictionDescends : RestrictionDescends p L := by
  apply (restriction_iff p L).mpr
  intro A _ _ _ _ _ g hg
  exact Family.baseChange_fiber_eq L p g hg

/-- Scalar extension on the Chow group of zero-cycles of a proper scheme. -/
def scalarExtension : CH0 p →+ CH0 (structureMap L p) :=
  restrict p L (restrictionDescends L p)

@[simp] theorem scalarExtension_mk (z : ZeroCycle X) :
    scalarExtension L p (mk p z) = mk _ (baseChange L p z) := rfl

@[simp] theorem scalarExtension_degree (a : CH0 p) :
    degree (structureMap L p) (scalarExtension L p a) = degree p a :=
  degree_restrict p L _ a

theorem scalarExtension_push (q : Y ⟶ Spec (.of K)) [IsProper q]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p) (a : CH0 p) :
    letI := extendMap_ft L p q f hf
    scalarExtension L q (push p q f hf a) =
      push _ _ (extendMap L p q f hf) (extendMap_snd L p q f hf) (scalarExtension L p a) := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L q)
  letI := extendMap_ft L p q f hf
  obtain ⟨z, rfl⟩ := mk_surjective p a
  rw [push_mk, scalarExtension_mk, scalarExtension_mk, push_mk, baseChange_push_ft L p q f hf]

end CH0

namespace Adelic

variable {k : Type} [Field k] [NumberField k] {V W : Scheme.{0}}
    (s : V ⟶ Spec (.of k)) [IsProper s]

theorem respectsRelations : RespectsRelations s :=
  descends_of_restriction s fun v _ => CH0.restrictionDescends v.FieldAt s

/-- Diagonal localisation with its finite, real and complex components. -/
def localization (v : Place k) : CH0 s →+ Local s v :=
  loc s (respectsRelations s) v

theorem localization_eq_quotient (v : Place k) (a : CH0 s) :
    localization s v a = quotient s v (CH0.scalarExtension v.FieldAt s a) := by
  obtain ⟨z, rfl⟩ := CH0.mk_surjective s a
  rfl

/-- Diagonal localisation from the completed global Chow group. -/
def diagonal : ModCompletion (CH0 s) →+ (∀ v, ModCompletion (Local s v)) :=
  completedLoc (localization s)

end Adelic
end ConjectureE
