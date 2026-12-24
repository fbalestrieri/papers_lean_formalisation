import ConjectureE.Core.LocalPairing
import ConjectureE.Core.Localization

/-! # Finite exceptional sets and division with zero local degree

At a real place the degree is taken modulo two, and division by two
is handled inside the degree kernel.
-/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Adelic
open ZeroCycle Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

theorem localClass_lifts (v : Place k) (z : ZeroCycle (localScheme p v)) :
    (degrees p).Lifts v (localClass p v z) (degree (over p v) z) := by
  cases v with
  | finite v => exact ⟨fun _ => rfl, fun h => False.elim h⟩
  | real v h => exact ⟨fun h => False.elim h, fun _ => rfl⟩
  | complex v h => exact ⟨fun h => False.elim h, fun h => False.elim h⟩

theorem targets_lifts (t : Points p) (v : Place k) :
    (degrees p).Lifts v (targets p t v) 1 := by
  haveI := LocallyOfFiniteType.jacobsonSpace (over p v)
  haveI : LocallyOfFiniteType ((t v).val ≫ over p v) := by rw [(t v).property]; infer_instance
  haveI := locallyOfFiniteType_of_comp (t v).val (over p v)
  have e := localClass_lifts p v (ofFieldPoint (t v).val)
  rw [degree_of_rational_point _ _ (t v).property] at e
  exact e

theorem localization_lifts (a : CH0 p) (v : Place k) :
    (degrees p).Lifts v (localization p v a) (CH0.degree p a) := by
  obtain ⟨z,rfl⟩ := CH0.mk_surjective p a
  have e := localClass_lifts p v (baseChange v.FieldAt p z)
  rw [degree_baseChange] at e
  exact e

theorem lifts_sub (v : Place k) {x y : Local p v} {d e : ℤ}
    (hx : (degrees p).Lifts v x d) (hy : (degrees p).Lifts v y e) :
    (degrees p).Lifts v (x - y) (d - e) := by
  constructor
  · intro h; rw [map_sub, hx.1 h, hy.1 h]
  · intro h; rw [map_sub, hx.2 h, hy.2 h, map_sub]

theorem lifts_zero (v : Place k) : (degrees p).Lifts v 0 0 :=
  ⟨fun _ => map_zero _, fun _ => (map_zero _).trans (map_zero _).symm⟩

theorem real_two (v : Place k) (hv : v.isReal) (x : Local p v) : (2 : ℕ) • x = 0 := by
  cases v with
  | real v h => exact CH0.RealModified.two_smul (over p (.real v h)) _
  | finite | complex => exact False.elim hv

/-- At every place one can divide a degree-zero class in the kernel of
the degree, including division by the residue characteristic or by two. -/
theorem divide_zero (v : Place k) {n : ℕ} (hn : 0 < n)
    (x : Local p v) (hx : (degrees p).Lifts v x 0)
    (div : ∃ w, x = n • w) :
    ∃ w, (degrees p).Lifts v w 0 ∧ x = n • w := by
  obtain ⟨w,rfl⟩ := div
  cases v with
  | finite v =>
    refine ⟨w, ⟨?_,fun h => False.elim h⟩, rfl⟩
    intro h
    have e := hx.1 h
    rw [map_nsmul, nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Int.natCast_pos.mpr hn).ne'
  | real v h =>
    have e := real_two p (.real v h) trivial w
    rcases Nat.even_or_odd n with ⟨r,er⟩ | ⟨r,er⟩
    · refine ⟨0,lifts_zero p _,?_⟩
      rw [er, ← two_mul, mul_comm 2, mul_smul, e, smul_zero, smul_zero]
    · have eq : n • w = w := by
        rw [er, add_smul, mul_comm 2, mul_smul, e, smul_zero, one_smul, zero_add]
      exact ⟨w,eq ▸ hx,rfl⟩
  | complex v h => exact ⟨w, ⟨fun h => False.elim h, fun h => False.elim h⟩, rfl⟩

/-- Injectivity of degree modulo `n` at the finite places outside a
finite exceptional set containing the Archimedean places. -/
def DegreeOutside (n : ℕ) : Prop :=
  ∃ S : Set (Place k), S.Finite ∧ ∀ v ∉ S, ∃ hv : v.isFin,
    Function.Injective (reduceMap (dvd_refl n) (deg p v hv))

end
end ConjectureE.Adelic
