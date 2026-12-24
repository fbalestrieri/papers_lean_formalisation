import ConjectureE.SheafLift.CyclicSections

/-! # The obstruction to cyclic descent in degree three -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left
variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]

open Torsor
variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U} [Fintype G]

variable (t : Torsor i r)
include t

theorem lifts_orbit {x : Sec (two A) U} {d : Sec (two A) T}
    (hd : orbitSum r (two A) d = 0) (h : Lifts A (res (two A) i x - d)) :
    Lifts A (Fintype.card G • x) := by
  haveI := t.surj
  obtain ⟨b,hb⟩ := h
  obtain ⟨y,hy⟩ := t.fixed (orbitSum r (one A) b) (orbit_fixed t b)
  refine ⟨y,res_injective _ i ?_⟩
  rw [← natural,hy,orbit_natural,hb,map_sub,hd,sub_zero,orbit_res t,map_nsmul]

variable [IsCyclic G] [Nontrivial G]

theorem solve_first_diff (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (first : Function.Surjective (atTest (proj A) U))
    (d : Sec (two A) T) (hd : orbitSum r (two A) d = 0) (h : Lifts A d) :
    ∃ c, res (two A) (r g) c - c = d := by
  haveI := t.surj
  obtain ⟨b,hb⟩ := h
  obtain ⟨w,hw⟩ := t.fixed (orbitSum r (one A) b) (orbit_fixed t b)
  have h0 : atTest (last A) U w = 0 := by
    apply res_injective _ i
    rw [← natural,hw,orbit_natural,hb,hd,map_zero]
  obtain ⟨a,ha⟩ := exact_at (nextObj A) U w h0
  obtain ⟨q,hq⟩ := first a
  obtain ⟨v,hv⟩ := orbit_surj t q
  obtain ⟨y,hy⟩ := orbit_kernel t g gen (b - atTest (step A) T v) (by
    rw [map_sub,← orbit_natural,hv,natural,step_apply,hq,ha,hw,sub_self])
  refine ⟨atTest (last A) T y,?_⟩
  rw [← natural,← map_sub,hy,map_sub,last_zero,hb,sub_zero]

/-- If the norm kernel in degree two consists of generator differences
modulo boundaries, degree-three classes split by the torsor already vanish. -/
theorem cyclic_lift_three (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (first : Function.Surjective (atTest (proj A) U))
    (diff : ∀ d : Sec (two A) T, orbitSum r (two A) d = 0 →
      ∃ c, Lifts A (d - (res (two A) (r g) c - c)))
    (z : Sec (nextObj (two A)) U)
    (h : ∃ y, atTest (proj (two A)) T y = res _ i z) :
    ∃ x, atTest (proj (two A)) U x = z := by
  haveI := t.surj
  obtain ⟨y,hy⟩ := h
  obtain ⟨d,hd⟩ := exact_at (two A) T (res _ (r g) y - y) (by
    rw [map_sub,natural,hy,res_comp,t.over,sub_self])
  have hn : orbitSum r (two A) d = 0 := by
    apply atTest_injective (Injective.ι _) T
    rw [orbit_natural,hd,orbit_diff t,map_zero]
  obtain ⟨c,hc⟩ := diff d hn
  obtain ⟨a,ha⟩ := solve_first_diff t g gen first _ (by
    rw [map_sub,hn,orbit_diff t,sub_zero]) hc
  have eq : res (two A) (r g) (a + c) - (a + c) = d := by
    rw [map_add,add_sub_add_comm,ha,sub_add_cancel]
  let w := y - atTest (Injective.ι (two A)) T (a+c)
  have hw : res _ (r g) w = w := by
    apply sub_eq_zero.mp
    unfold w
    rw [map_sub,sub_sub_sub_comm,← hd,← natural,← map_sub,eq,sub_self]
  obtain ⟨x,hx⟩ := t.fixed w (gen_fixed t g gen w hw)
  refine ⟨x,res_injective _ i ?_⟩
  rw [← natural,hx]
  unfold w
  rw [map_sub,proj_zero,sub_zero,hy]

end
end ConjectureE.SheafLift.Third
