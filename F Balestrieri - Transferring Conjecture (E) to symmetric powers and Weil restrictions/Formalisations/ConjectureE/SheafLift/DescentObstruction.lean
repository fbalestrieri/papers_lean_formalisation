import ConjectureE.SheafLift.ThreeCocycles

/-! # The degree-three obstruction to descending a degree-two class -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A B : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U}

theorem obstruction (t : Torsor i r)
    (a : G → Sec (one A) T) (b : G → G → Sec (mid A) T)
    (hb : ∀ g h, atTest (step A) _ (b g h) = coboundary r a g h) :
    ∃ c : G → G → G → Sec A T, Cycle r c ∧
      ∀ g h l, delta r b g h l = atTest (Injective.ι A) T (c g h l) := by
  have H (g h l : G) : atTest (step A) T (delta r b g h l) = 0 := by
    rw [delta_map]
    simp_rw [hb]
    exact delta_boundary t a g h l
  choose c hc using fun g h l => step_exact A _ (H g h l)
  refine ⟨c,?_,fun g h l => (hc g h l).symm⟩
  intro s g h l
  apply atTest_injective (Injective.ι A) T
  simp only [map_add,natural,hc]
  exact cycle_delta t b s g h l

theorem descend_two (t : Torsor i r)
    (z : Sec (two A) T) (a : G → Sec (one A) T) (b : G → G → Sec (mid A) T)
    (ha : ∀ g, atTest (last A) T (a g) = res _ (r g) z - z)
    (hb : ∀ g h, atTest (step A) T (b g h) = coboundary r a g h)
    (hc : ∀ g h l, delta r b g h l = 0) :
    ∃ x : Sec (two A) U, Lifts A (res _ i x - z) := by
  obtain ⟨v,hv⟩ := t.solve_two b (fun g h l => sub_eq_zero.mp (hc g h l))
  obtain ⟨u,hu⟩ := t.solve_one (fun g => a g - atTest (step A) T (v g)) (by
    intro g h
    have H := hb g h
    rw [← hv,map_sub,map_add,natural,coboundary] at H
    dsimp only
    rw [map_sub]
    abel_nf at H ⊢
    grind)
  obtain ⟨x,hx⟩ := t.fixed (z - atTest (last A) _ u) (by
    intro g
    apply sub_eq_zero.mp
    rw [map_sub,sub_sub_sub_comm,← natural,← map_sub,hu,map_sub,last_zero,sub_zero,
      ha,sub_self])
  exact ⟨x,-u,by rw [hx,map_neg,sub_sub_cancel_left]⟩

theorem descend_changed {Y : Scheme.{0}} {C : Ab Y} {S V : Y.Etale}
    {H : Type} [Group H] {s : H → (S ⟶ S)} {j : S ⟶ V}
    (t : Torsor j s) (φ : H → G) (mul : ∀ g h, φ (g*h) = φ g * φ h)
    (f : ChainMap A T C S) (sq : ∀ g, f.Square f (r (φ g)) (s g))
    (z : Sec (two A) T) (a : G → Sec (one A) T) (b : G → G → Sec (mid A) T)
    (ha : ∀ g, atTest (last A) T (a g) = res _ (r g) z - z)
    (hb : ∀ g h, atTest (step A) T (b g h) = coboundary r a g h)
    (d : H → H → Sec C S)
    (hd : ∀ g h l, f.zero (delta r b (φ g) (φ h) (φ l)) =
      atTest (Injective.ι C) S (delta s d g h l)) :
    ∃ x : Sec (two C) V, Lifts C (res _ j x - f.second z) := by
  apply descend_two t _ (fun g => f.first (a (φ g)))
    (fun g h => f.zero (b (φ g) (φ h)) - atTest (Injective.ι C) S (d g h))
  · intro g
    rw [← f.last_comm,ha,map_sub,(sq g).second]
  · intro g h
    simp only [map_sub,step_zero,sub_zero,← f.step_comm,hb,coboundary,map_add,(sq g).first,mul]
  intro g h l
  rw [delta_sub,← delta_map,← hd,sub_eq_zero]
  simp only [delta,mul,map_add,map_sub,(sq g).zero]

end
end ConjectureE.SheafLift.Third
