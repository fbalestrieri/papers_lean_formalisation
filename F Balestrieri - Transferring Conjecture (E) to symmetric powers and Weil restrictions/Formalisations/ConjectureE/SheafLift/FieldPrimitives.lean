import ConjectureE.SheafLift.CochainInflation

/-! # Killing the obstruction after a finite extension -/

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
variable {k : Type} [Field k] {E F L : Level k}
    {A B : Ab (space k)}

theorem vanishes [NumberField k]
    (c : Gal(E/k) → Gal(E/k) → Gal(E/k) → atField (gm k) E)
    (hc : Cycle (onField k E) c) :
    ∃ (F : Level k) (h : E ≤ F) (b : Gal(F/k) → Gal(F/k) → atField (gm k) F),
      ∀ g j l, delta (onField k F) b g j l = upThree h c g j l := by
  obtain ⟨b,a,x,hb,ha,hx⟩ :=
    partial_primitive (field_torsor k E) number_field_lift c hc
  obtain ⟨F,h,y,hy⟩ := lifts_after (last (gm k)) x
  refine ⟨F,h,finish_primitive (field_torsor k F) (pid_lift k F) _
    (upTwo h b) (upOne h a) y ?_ ?_ ?_⟩
  · intro g j l
    rw [up_delta,upThree,hb,← natural]
    rfl
  · intro g j
    rw [up_boundary,upTwo,ha,← natural]
    rfl
  intro g
  rw [hy,res_higher,← map_sub,hx,← natural]
  rfl

theorem multiple {X : Scheme.{0}} {A : Ab X} {T : X.Etale}
    {G : Type} [Group G] [Fintype G] {r : G → (T ⟶ T)}
    (b : G → G → Sec A T) {n : ℕ} (h : ∀ g j l, n • delta r b g j l = 0) :
    ∃ a : G → Sec A T, ∀ g j, coboundary r a g j =
      (n * Fintype.card G) • b g j := by
  let c (g j : G) := n • b g j
  have H (g j l : G) : res A (r g) (c j l) + c g (j*l) =
      c g j + c (g*j) l := by
    have e := h g j l
    rw [delta,smul_sub,sub_eq_zero,smul_add,smul_add,← map_nsmul] at e
    exact e
  refine ⟨fun g => ∑ l, c g l,fun g j => ?_⟩
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => H g j l)
  have he : ∑ l, c g (j*l) = ∑ l, c g l :=
    Fintype.sum_equiv (Equiv.mulLeft j) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ] at e
  rw [coboundary,map_sum,add_comm,e,add_sub_cancel_right]
  rw [Nat.mul_comm,mul_smul]

end
end ConjectureE.SheafLift.Third
