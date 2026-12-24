import ConjectureE.SheafLift.FieldPrimitives
import ConjectureE.SheafLift.GeometricPicard

/-! # A finite-order primitive after raising the Kummer level -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale
variable {k : Type} [Field k] [NumberField k] {E F L : Level k}
    {A B : Ab (space k)}

theorem roots_after {n : ℕ} (hn : 0 < n) (a : Gal(E/k) → atField (gm k) E) :
    ∃ (F : Level k) (h : E ≤ F) (d : Gal(F/k) → atField (gm k) F), ∀ g,
      n • d g = upOne h a g := by
  let m := n • 𝟙 (gm k)
  haveI : Epi m := power_epi (𝟙 (space k)) hn
  have H := finite_stage (E := E) (fun i {F} h => ∃ y : atField (gm k) F,
      atTest m (test k F) y = res _ (higher h) (a i))
    (fun i => lifts_after m (a i)) (by
      rintro i F L h e ⟨y,hy⟩
      exact ⟨res _ (higher e) y,by rw [natural,hy,res_comp,higher_comp]⟩)
  obtain ⟨F,h,lift⟩ := H
  choose d hd using lift
  refine ⟨F,h,fun g => d (restrictGal h g),fun g => ?_⟩
  exact (power_at n _ _).symm.trans (hd _)

theorem bounded_primitive {n : ℕ} (hn : 0 < n)
    (b : Gal(E/k) → Gal(E/k) → atField (gm k) E)
    (hb : ∀ g j l, n • delta (onField k E) b g j l = 0) :
    ∃ (F : Level k) (h : E ≤ F) (d : Gal(F/k) → Gal(F/k) → atField (gm k) F),
      (∀ g j l, delta (onField k F) d g j l = upThree h (delta (onField k E) b) g j l) ∧
      ∀ g j, (n * Fintype.card Gal(E/k)) • d g j = 0 := by
  obtain ⟨a,ha⟩ := multiple b hb
  obtain ⟨F,h,v,hv⟩ := roots_after (Nat.mul_pos hn (Fintype.card_pos (α := Gal(E/k)))) a
  refine ⟨F,h,fun g j => upTwo h b g j - coboundary (onField k F) v g j,?_,?_⟩
  · intro g j l
    rw [delta_sub,delta_boundary (field_torsor k F),sub_zero,up_delta]
  intro g j
  have he := up_boundary h a g j
  rw [upTwo,ha,map_nsmul] at he
  dsimp only
  rw [smul_sub,sub_eq_zero,upTwo,← he,coboundary,coboundary,smul_sub,smul_add,
    ← map_nsmul,hv,hv,hv]

/-- Every finite-order three-cocycle of units admits a primitive with
finite-order values, after enlarging both the field and the order. -/
theorem finite_order_primitive {n : ℕ} (hn : 0 < n)
    (c : Gal(E/k) → Gal(E/k) → Gal(E/k) → atField (gm k) E)
    (hc : Cycle (onField k E) c) (ht : ∀ g j l, n • c g j l = 0) :
    ∃ (L : Level k) (h : E ≤ L) (m : ℕ), 0 < m ∧ n ∣ m ∧
      ∃ d : Gal(L/k) → Gal(L/k) → atField (gm k) L,
        (∀ g j l, delta (onField k L) d g j l = upThree h c g j l) ∧
        ∀ g j, m • d g j = 0 := by
  obtain ⟨F,h,b,hb⟩ := vanishes c hc
  obtain ⟨L,e,d,hd,htor⟩ := bounded_primitive hn b (by
    intro g j l
    rw [hb,upThree,← map_nsmul,ht,map_zero])
  refine ⟨L,h.trans e,n * Fintype.card Gal(F/k),Nat.mul_pos hn Fintype.card_pos,
    dvd_mul_right _ _,d,?_,htor⟩
  have H : delta (onField k F) b = upThree h c := funext fun _ => funext fun _ => funext (hb _ _)
  intro g j l
  rw [hd,H,up_comp]

end
end ConjectureE.SheafLift.Third
