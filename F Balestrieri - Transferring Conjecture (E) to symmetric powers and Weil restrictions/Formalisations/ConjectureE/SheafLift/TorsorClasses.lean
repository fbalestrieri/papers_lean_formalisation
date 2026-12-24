import ConjectureE.SheafLift.SectionClasses
import ConjectureE.Tsen.FactorSets
import ConjectureE.SheafLift.InjectiveCocycles

/-! # Cocycles on field torsors and the étale cohomology class -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U}

def cohomMap (A : Ab X) : global (two A) →+ Sheaf.H.{0} A 2 where
  toFun := cohom A
  map_zero' := by
    unfold cohom classOf shift
    rw [map_zero,Ext.mk₀_zero,Ext.zero_comp,Ext.zero_comp]
  map_add' x y := by
    unfold cohom classOf shift
    rw [map_add,Ext.mk₀_add,Ext.add_comp,Ext.add_comp]

theorem cohom_vanish {x : global (two A)} : cohom A x = 0 ↔ Lifts A x := by
  have h : cohom A 0 = 0 := map_zero (cohomMap A)
  rw [← h,cohom_eq,sub_zero]

theorem HasDefect.add {x y : Sec (two A) T} {c d : G → G → Sec A T}
    (h : HasDefect A r x c) (k : HasDefect A r y d) :
    HasDefect A r (x+y) (fun g l => c g l + d g l) := by
  obtain ⟨u,b,hu,hb,e⟩ := h
  obtain ⟨v,a,hv,ha,f⟩ := k
  refine ⟨u+v,fun g => b g + a g,by rw [map_add,hu,hv],fun g => ?_,fun g l => ?_⟩
  · rw [map_add,hb,ha,map_add]; abel
  rw [map_add,e,f,map_add,sub_add_sub_comm,add_add_add_comm]

theorem Torsor.realize_defect (t : Torsor i r) (c : G → G → Sec A T)
    (hc : ∀ g h l, res A (r g) (c h l) + c g (h*l) = c g h + c (g*h) l) :
    ∃ x : Sec (two A) U, HasDefect A r (res (two A) i x) c := by
  obtain ⟨b,hb⟩ := t.solve_two (A := mid A) (fun g l => atTest (Injective.ι A) T (c g l))
    (fun g h l => by rw [← natural,← map_add,hc,map_add])
  obtain ⟨y,hy⟩ := t.solve_one (A := one A) (fun g => atTest (step A) T (b g)) (by
    intro g l
    have e := congrArg (atTest (step A) T) (hb g l)
    rw [map_sub,map_add,natural,step_zero,sub_eq_zero] at e
    exact e.symm)
  obtain ⟨x,hx⟩ := t.fixed (atTest (last A) T y) (by
    intro g
    apply sub_eq_zero.mp
    rw [← natural,← map_sub,hy,last_zero])
  exact ⟨x,y,b,hx.symm,fun g => (hy g).symm,fun g l => (hb g l).symm⟩

theorem Torsor.boundary_iff (t : Torsor i r) {x : Sec (two A) U}
    {c : G → G → Sec A T} (h : HasDefect A r (res _ i x) c)
    (hs : Function.Surjective (atTest (proj A) T)) :
    Lifts A x ↔ ∃ a : G → Sec A T, ∀ g l, a g + res A (r g) (a l) - a (g*l) = c g l := by
  refine ⟨?_,fun ⟨a,ha⟩ => t.lift (h.kill a ha)⟩
  rintro ⟨u,rfl⟩
  obtain ⟨y,b,hy,hb,e⟩ := h
  obtain ⟨w,hw⟩ := exact_at (nextObj A) T (y - res _ i u)
    (by rw [map_sub,natural,hy,sub_self])
  obtain ⟨v,rfl⟩ := hs w
  have hv : atTest (step A) T v = y - res _ i u := hw
  have he (g : G) : atTest (step A) T (b g - (res _ (r g) v - v)) = 0 := by
    rw [map_sub,map_sub,natural,hb,hv,map_sub,res_comp,t.over]
    abel
  choose a ha using fun g => step_exact A _ (he g)
  refine ⟨a,fun g l => atTest_injective (Injective.ι A) T ?_⟩
  rw [map_sub,map_add,natural,ha,ha,ha,map_sub,map_sub,res_comp,t.mul,e]
  abel

end
end ConjectureE.SheafLift
