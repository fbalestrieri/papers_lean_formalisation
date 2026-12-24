import Transfer.Archimedean
import Transfer.Completion

/-! # The return to the ground field in Proposition 4.3

We separate the sum over local factors from the degree correction over F.
All congruences in the pushforward calculation are in ordinary Chow groups.
-/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Transfer
open ZeroCycle Adelic Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F : Type} [Field F] {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) [IsProper p]

/-- At one place, equality of cycles after summing proper pushforwards
lets us sum the congruences of Chow classes, even for repeated factors. -/
theorem sum_transfer_congr {J : Type} [Fintype J] (E : J → Type)
    [∀ j, Field (E j)] [∀ j, Algebra F (E j)] [∀ j, Module.Finite F (E j)]
    (a : ∀ j, CH0 (structureMap (E j) p))
    (t : ∀ j, RationalPoint (structureMap (E j) p)) {c z : ZeroCycle X}
    (hc : ∑ j, ZeroCycle.norm (E j) p
      (sectionCycle (structureMap (E j) p) (t j).val (t j).property) = c)
    {n N : ℕ} (hn : n ∣ N) (hz : ∃ w, c - z = N • w)
    (ht : ∀ j, ModN.mkQ n (a j) =
      ModN.mkQ n (RationalPoint.cls (structureMap (E j) p) (t j))) :
    ModN.mkQ n (∑ j, CH0.transfer p (E j) (CH0.normDescends p (E j)) (a j)) =
      ModN.mkQ n (CH0.mk p z) := by
  trans ModN.mkQ n (CH0.mk p c)
  · rw [← hc,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (reduceMap (dvd_refl n)
      (CH0.transfer p (E j) (CH0.normDescends p (E j)))) (ht j)
  obtain ⟨w,hw⟩ := hz
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,hw,map_nsmul,map_nsmul,smul_mod_zero hn]

variable [NumberField F]

/-- The conclusion of Proposition 4.3, before modifying at infinity. -/
def OrdinaryCycleApproximation : Prop :=
  ∀ (d : ℤ) (n : ℕ), 0 < n → ∀ S : Set (Place F), S.Finite →
    ∀ z, OrthogonalCycles p d z →
      ∃ a : CH0 p, CH0.degree p a = d ∧ ∀ v ∈ S,
        ModN.mkQ n (CH0.scalarExtension v.FieldAt p a) =
          ModN.mkQ n (CH0.mk (Adelic.over p v) (z v))

/-- The degree requirement makes the condition of Proposition 4.4
equivalent to the conclusion of Proposition 4.3, also for even n. -/
theorem ordinary_iff_modified (hp : Variety p) :
    OrdinaryCycleApproximation p ↔ CycleApproximation p := by
  constructor
  · intro app d n hn S hS z hz
    obtain ⟨a,ha,hm⟩ := app d n hn S hS z hz
    refine ⟨a,ha,fun v hv => ?_⟩
    rw [localization_eq_quotient]
    exact congrArg (reduceMap (dvd_refl n) (quotient p v)) (hm v hv)
  intro app d n hn S hS z hz
  obtain ⟨a,ha,hm⟩ := app d n hn S hS z hz
  refine ⟨a,ha,fun v hv => ordinary_congruence p hp v hn _ _ ?_ ?_⟩
  · rw [CH0.scalarExtension_degree,CH0.degree_mk,ha,hz.1]
  rw [← localization_eq_quotient]
  exact hm v hv

/-- Subtracting q times the reference point fixes the degree without
changing any of the prescribed congruences. -/
theorem pushdown_adjust (L : Type) [Field L] [Algebra F L] [Module.Finite F L]
    (x : ClosedPoint X) {d : ℤ} {n N q : ℕ} (hn : n ∣ N) (hq : N ∣ q)
    (hr : (Module.finrank F L : ℤ) = d + q * degree p (point x))
    (a : CH0 (structureMap L p)) (ha : CH0.degree _ a = 1)
    (S : Set (Place F)) (z : ∀ v, ZeroCycle (localScheme p v))
    (hm : ∀ v ∈ S, ModN.mkQ n (CH0.scalarExtension v.FieldAt p
      (CH0.transfer p L (CH0.normDescends p L) a)) =
        ModN.mkQ n (CH0.mk (Adelic.over p v) (z v))) :
    ∃ b : CH0 p, CH0.degree p b = d ∧ ∀ v ∈ S,
      ModN.mkQ n (CH0.scalarExtension v.FieldAt p b) =
        ModN.mkQ n (CH0.mk (Adelic.over p v) (z v)) := by
  refine ⟨CH0.transfer p L (CH0.normDescends p L) a - q • CH0.mk p (point x),?_,?_⟩
  · rw [map_sub,degree_transfer,map_nsmul,CH0.degree_mk,ha,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,hr,add_sub_cancel_right]
  intro v hv
  rw [map_sub,map_sub,map_nsmul,map_nsmul,smul_mod_zero (hn.trans hq),sub_zero,hm v hv]

end
end ConjectureE.Transfer
