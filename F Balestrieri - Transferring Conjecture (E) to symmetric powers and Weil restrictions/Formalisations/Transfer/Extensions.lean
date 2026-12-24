import ConjectureE.Adelic.AdelicPadding

/-! # Effective local cycles in Proposition 3.2

The congruences here hold in the free group of zero-cycles. They retain
the multiplicities needed to prescribe the completed extension algebras.
-/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Transfer
open ZeroCycle Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p]

/-- Proposition 3.2(i), for any finite set of places already enlarged as
desired. The common positive degree can be chosen arbitrarily large.
Neither orthogonality nor Brauer finiteness is needed for this part. -/
theorem proposition_3_2_i (S : Set (Place F)) (hS : S.Finite)
    (d : ℤ) (z : ∀ v, ZeroCycle (localScheme p v))
    (hz : ∀ v ∈ S, degree (Adelic.over p v) (z v) = d)
    (P : ClosedPoint Y) {N : ℕ} (hN : 0 < N) (lower : ℕ) :
    ∃ (q r : ℕ), N ∣ q ∧ lower < r ∧
      (r : ℤ) = d + q * degree p (point P) ∧
      ∀ v ∈ S, ∃ c : LocalEffective p v, degree (Adelic.over p v) c.val = (r : ℤ) ∧
        ∃ w, c.val - z v = N • w := by
  classical
  let e := fieldDegree (residueMap p P.val)
  have he : degree p (point P) = (e : ℤ) := degree_point p P
  have hepos : 0 < e := Int.natCast_pos.mp (he ▸ degree_point_pos p P)
  choose B hB using fun v : Place F =>
    effective_padding (Adelic.over p v) hepos hN _
      (effective_baseChange_point p v.FieldAt P)
      ((degree_baseChange v.FieldAt p (point P)).trans he) (z v)
  let D := hS.toFinset.sup B + d.natAbs + lower + 1
  let q := N * D
  have hD : d.natAbs + lower < D := by unfold D; omega
  have hq : D ≤ q := le_mul_of_one_le_left (Nat.zero_le _) hN
  have hlarge : (lower : ℤ) < d + q * degree p (point P) := by
    have := le_mul_of_one_le_right (Int.natCast_nonneg q)
      (show 1 ≤ degree p (point P) by have := degree_point_pos p P; omega)
    omega
  let r := (d + q * degree p (point P)).toNat
  have hr : (r : ℤ) = d + q * degree p (point P) :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨q,r,dvd_mul_right _ _,by omega,hr,?_⟩
  intro v hv
  have hvB : B v ≤ hS.toFinset.sup B := Finset.le_sup (f := B) (hS.mem_toFinset.mpr hv)
  obtain ⟨w, hw, heff⟩ := hB v D (by unfold D; omega)
  refine ⟨⟨z v + N • w,heff⟩, ?_, w, add_sub_cancel_left _ _⟩
  dsimp only
  rw [map_add, map_nsmul, hz v hv, hw, hr, he, nsmul_eq_mul]
  unfold q
  push_cast
  ring

end
end ConjectureE.Transfer
