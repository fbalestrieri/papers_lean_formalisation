import ConjectureE.Core.FamilyRational
import ConjectureE.CurveMap.PrincipalFamily

/-! # The Chow group of zero-cycles on a proper scheme

In characteristic zero the finite-family and principal-divisor subgroups
of cycles agree. In particular the latter is killed by degree and is
preserved by proper pushforward and arbitrary field extension.
-/

open AlgebraicGeometry CategoryTheory ConjectureEGeometry
namespace ConjectureE
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

theorem rationalEquivalence_le_relations : Chow.rationalEquivalence X ≤ relations p := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨E,f,rfl⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  haveI := LocallyOfFiniteType.jacobsonSpace p
  let q := E.inclusion ≫ p
  change CH0.mk p (ZeroCycle.push E.inclusion (Chow.principalDivisor E.curve f)) = 0
  rw [← CH0.push_mk q p E.inclusion rfl, CurveMap.principal_family q f, map_zero]

/-- Equality of the two presentations as subgroups of the very same
free abelian group on closed points, before taking any completion. -/
theorem relations_eq_rationalEquivalence : relations p = Chow.rationalEquivalence X :=
  le_antisymm (relations_le_rationalEquivalence p) (rationalEquivalence_le_relations p)

namespace CH0

/-- The canonical identification with the Chow group defined by principal
divisors on embedded curves. -/
def comparison : CH0 p ≃+ Chow.CH0 X :=
  QuotientAddGroup.quotientAddEquivOfEq (relations_eq_rationalEquivalence p)

end CH0
end
end ConjectureE
