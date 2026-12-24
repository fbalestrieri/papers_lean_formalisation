import ConjectureE.ComparisonTheory.GodementCoherent

/-! # Cycle sections, boundaries, and comparison with singular cycles -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory TopologicalSpace Lefschetz.Support
open Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial

namespace Co

variable {X Y Z : TopCat.{0}} {x y : X} {K L : Type} [CommRing K] [CommRing L]
    {n m : ℕ}

abbrev Cycle (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) := cocycles (chains X) K n

def cycleSection (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :
    Cycle X K n →+ (Zs X K n).sections where
  toFun c := ⟨fun x => ⟨germ x K n c.val,by
    change germ x K (n+1) (deriv c.val) = 0
    rw [show deriv c.val = 0 from c.property,map_zero]⟩,(take X K n c.val).property⟩
  map_zero' := Subtype.ext (funext fun x => Subtype.ext (map_zero (germ x K n)))
  map_add' c b := Subtype.ext (funext fun x => Subtype.ext (map_add (germ x K n) c.val b.val))

theorem cycle_surj [T2Space X] [ParacompactSpace X] (n : ℕ) :
    Function.Surjective (cycleSection X K n) := by
  intro t
  obtain ⟨u,hu⟩ := take_surj n ((inc X K n).global t)
  have he (x : X) : germ x K n u = (t.val x).val := congrFun (congrArg Subtype.val hu) x
  have hd (x : X) : germ x K (n+1) (deriv u) = 0 := by
    rw [← germ_diff,he]
    exact (t.val x).property
  obtain ⟨v,hv,hd'⟩ := trivial_primitive hd (d_d u _ _)
  have hc : deriv (u-v) = 0 := by
    rw [deriv,map_sub]
    exact sub_eq_zero.mpr hd'.symm
  refine ⟨⟨u-v,hc⟩,Subtype.ext (funext fun x => Subtype.ext ?_)⟩
  change germ x K n (u-v) = (t.val x).val
  rw [map_sub,hv,sub_zero,he]

theorem cycle_step (u : SC X K n) :
    cycleSection X K (n+1) (intoCycles (chains X) K (n+1) u) =
      (step X K n).global (take X K n u) := rfl

theorem cycle_zero (c : Cycle X K n) (h : cycleSection X K n c = 0) : cls c = 0 :=
  trivial_class c (fun x => congrArg Subtype.val (congrFun (congrArg Subtype.val h) x))

theorem cycle_kernel [T2Space X] [ParacompactSpace X] (c : Cycle X K (n+1)) :
    cls c = 0 ↔ ∃ s, (step X K n).global s = cycleSection X K (n+1) c := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (cls_zero c).mp h
    have e : intoCycles (chains X) K (n+1) u = c := Subtype.ext hu
    exact ⟨take X K n u,(cycle_step u).symm.trans (congrArg _ e)⟩
  · rintro ⟨s,hs⟩
    obtain ⟨u,rfl⟩ := take_surj n s
    have ht := cycle_zero (c - intoCycles (chains X) K (n+1) u) (by
      rw [map_sub,cycle_step,hs,sub_self])
    rw [cls,map_sub,sub_eq_zero] at ht
    exact ht.trans ((cls_zero _).mpr ⟨u,rfl⟩)

end Co

end Godement

end
end ConjectureE.GeometricCohomology
