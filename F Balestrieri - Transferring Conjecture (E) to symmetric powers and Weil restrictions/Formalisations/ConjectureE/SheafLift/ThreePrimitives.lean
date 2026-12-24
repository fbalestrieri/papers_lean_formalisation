import ConjectureE.SheafLift.ThreeCocycles

/-! # From third cohomology to finite Galois cochains -/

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

theorem difference_of_lift (t : Torsor i r)
    (lift : Function.Surjective (atTest (proj A) U))
    (d : G → Sec A T) (hd : ∀ g h, coboundary r d g h = 0) :
    ∃ x, ∀ g, res A (r g) x - x = d g := by
  obtain ⟨y,hy⟩ := t.solve_one (A := mid A) (fun g => atTest (Injective.ι A) T (d g)) (by
    intro g h
    have H := hd g h
    rw [coboundary,sub_eq_zero] at H
    dsimp only
    rw [← natural,← map_add,H])
  obtain ⟨z,hz⟩ := t.fixed (atTest (proj A) T y) (by
    intro g
    apply sub_eq_zero.mp
    rw [← natural,← map_sub,hy,proj_zero])
  obtain ⟨w,hw⟩ := lift z
  obtain ⟨x,hx⟩ := exact_at A T (y - res _ i w) (by
    rw [map_sub,natural,hw,hz,sub_self])
  refine ⟨x,fun g => atTest_injective (Injective.ι A) T ?_⟩
  rw [map_sub,natural,hx,map_sub,res_comp,t.over,sub_sub_sub_cancel_right,hy]

/-- A primitive up to one more finite extension, where the residual
degree-two section x acquires a lift. -/
theorem partial_primitive (t : Torsor i r)
    (lift : Function.Surjective (atTest (proj (two A)) U))
    (c : G → G → G → Sec A T) (hc : Cycle r c) :
    ∃ (b : G → G → Sec (mid A) T) (a : G → Sec (one A) T) (x : Sec (two A) T),
      (∀ g h l, delta r b g h l = atTest (Injective.ι A) T (c g h l)) ∧
      (∀ g h, coboundary r a g h = atTest (step A) T (b g h)) ∧
      ∀ g, res _ (r g) x - x = atTest (last A) T (a g) := by
  obtain ⟨b,hb⟩ := solve_three t (A := mid A)
    (fun g h l => atTest (Injective.ι A) T (c g h l)) (by
      intro s g h l
      rw [← natural,← map_add,← map_add,hc,map_add])
  obtain ⟨a,ha⟩ := t.solve_two (A := one A) (fun g h => atTest (step A) T (b g h)) (by
    intro g h l
    have e := congrArg (atTest (step A) T) (hb g h l)
    rw [step_zero,delta_map,delta,sub_eq_zero] at e
    exact e)
  obtain ⟨x,hx⟩ := difference_of_lift t lift (fun g => atTest (last A) T (a g)) (by
    intro g h
    simp only [coboundary,← natural,← map_add,← map_sub,ha,last_zero])
  exact ⟨b,a,x,hb,ha,hx⟩

theorem finish_primitive (t : Torsor i r)
    (first : Function.Surjective (atTest (proj A) T))
    (c : G → G → G → Sec A T) (b : G → G → Sec (mid A) T)
    (a : G → Sec (one A) T) (y : Sec (one A) T)
    (hb : ∀ g h l, delta r b g h l = atTest (Injective.ι A) T (c g h l))
    (ha : ∀ g h, coboundary r a g h = atTest (step A) T (b g h))
    (hy : ∀ g, res _ (r g) (atTest (last A) T y) - atTest (last A) T y =
      atTest (last A) T (a g)) :
    ∃ d : G → G → Sec A T, ∀ g h l, delta r d g h l = c g h l := by
  have H (g : G) : ∃ v, atTest (step A) T v = a g - (res _ (r g) y - y) := by
    obtain ⟨w,hw⟩ := exact_at (nextObj A) T (a g - (res _ (r g) y - y)) (by
      rw [map_sub,map_sub,natural,hy,sub_self])
    obtain ⟨v,rfl⟩ := first w
    exact ⟨v,hw⟩
  choose v hv using H
  have he (g h : G) : atTest (step A) T (b g h - coboundary r v g h) = 0 := by
    rw [map_sub,← ha]
    unfold coboundary
    rw [map_sub,map_add,natural,hv,hv,hv,map_sub,map_sub,res_comp,t.mul]
    abel
  choose d hd using fun g h => step_exact A _ (he g h)
  refine ⟨d,fun g h l => atTest_injective (Injective.ι A) T ?_⟩
  rw [delta_map]
  simp_rw [hd]
  rw [delta_sub,delta_boundary t,sub_zero,hb]

end
end ConjectureE.SheafLift.Third
