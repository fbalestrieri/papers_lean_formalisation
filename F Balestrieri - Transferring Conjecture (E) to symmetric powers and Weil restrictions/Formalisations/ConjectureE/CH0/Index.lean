import ConjectureE.Core.BaseChange
import Mathlib.GroupTheory.Archimedean

/-!
# The index and the image of the degree map

The index generates the subgroup of degrees of zero-cycles. A Chow
class of a prescribed degree exists exactly when the index divides it.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section

namespace ConjectureE.CH0

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p]

/-- Nonnegative generator of the image of degree. It is positive for
a nonempty proper scheme and zero for the empty scheme. -/
def index : ℕ := (Int.subgroup_cyclic (degree p).range).choose.natAbs

theorem range_degree : (degree p).range = AddSubgroup.zmultiples (index p : ℤ) := by
  rw [index, Int.zmultiples_natAbs, AddSubgroup.zmultiples_eq_closure]
  exact (Int.subgroup_cyclic (degree p).range).choose_spec

theorem exists_degree_iff (d : ℤ) :
    (∃ z, degree p z = d) ↔ (index p : ℤ) ∣ d := by
  rw [← AddMonoidHom.mem_range, range_degree, Int.mem_zmultiples_iff]

theorem index_dvd_degree (z : CH0 p) : (index p : ℤ) ∣ degree p z :=
  (exists_degree_iff p _).mp ⟨z, rfl⟩

theorem exists_degree_index : ∃ z, degree p z = (index p : ℤ) :=
  (exists_degree_iff p _).mpr (dvd_refl _)

theorem index_dvd_point (x : ClosedPoint X) :
    index p ∣ fieldDegree (residueMap p x.val) :=
  Int.natCast_dvd_natCast.mp (index_dvd_degree p (mk p (ZeroCycle.point x)))

theorem index_pos [Nonempty X] : 0 < index p := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, hx⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := X))).nonempty
  have hp := ZeroCycle.degree_point_pos p ⟨x, hx⟩
  rw [ZeroCycle.degree_point, Int.natCast_pos] at hp
  exact Nat.pos_of_dvd_of_pos (index_dvd_point p ⟨x, hx⟩) hp

end ConjectureE.CH0
