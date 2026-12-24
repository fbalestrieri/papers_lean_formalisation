import ConjectureE.GeometricCohomology.SingularPurityInduction

/-! # Exactness on an open pair from the absolute cohomology -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

open Extension Leray
variable {U T : Opens X}

variable [MetrizableSpace X]

abbrev rho (i : W ≤ V) (K : Type) [Field K] (n : ℕ) :=
  restrict (incl i) K n

abbrev part (U V : Opens X) : V ⊓ U ≤ V := inf_le_left

theorem section_surjective (i : W ≤ V) (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (Extension.res (sheaf X K n) i) := by
  intro u
  obtain ⟨v,rfl⟩ := sections_surjective W K n u
  obtain ⟨w,rfl⟩ := shrink_surjective i K n v
  exact ⟨_,section_res i w⟩

theorem lift_cycle (i : W ≤ V) (h : Function.Surjective (rho i K n))
    (u : sectionCycles W K n) :
    ∃ v : sectionCycles V K n, restrictCycles i K n v = u := by
  obtain ⟨w,hw⟩ := h (classOfSection W K n u)
  obtain ⟨v,rfl⟩ := class_surjective V K n w
  have he : classOfSection W K n (u - restrictCycles i K n v) = 0 := by
    rw [map_sub,class_restrict]
    exact sub_eq_zero.mpr hw.symm
  obtain ⟨t,ht⟩ := class_kernel _ he
  obtain ⟨s,rfl⟩ := section_surjective i K (n-1) t
  refine ⟨coboundary V K n s + v,?_⟩
  have hf : restrictCycles i K n (coboundary V K n s) =
      coboundary W K n (Extension.res (sheaf X K (n-1)) i s) :=
    Subtype.ext (section_d_res i s n).symm
  rw [map_add,hf,ht,sub_add_cancel]

theorem class_zero_of_relative (h : Function.Injective (rho (part U V) K n))
    (u : sectionCycles V K n) (hu : u.val ∈ Relative (sheaf X K n) U V) :
    classOfSection V K n u = 0 := by
  apply h
  have he : restrictCycles (part U V) K n u = 0 := Subtype.ext hu
  rw [map_zero,rho,← class_restrict,he,map_zero]

theorem boundary_succ (h : Function.Surjective (rho (part U V) K n))
    (u : sectionCycles V K (n+1)) (hu : u.val ∈ Relative (sheaf X K (n+1)) U V)
    (hz : classOfSection V K (n+1) u = 0) : Boundary U (n+1) u.val := by
  obtain ⟨v,hv⟩ := class_kernel _ hz
  change sections (sheaf X K n) V at v
  have he : sectionD V K n (n+1) v = u.val := congrArg Subtype.val hv
  have hr : sectionD (V ⊓ U) K n (n+1)
      (Extension.res (sheaf X K n) (part U V) v) = 0 := by
    rw [section_d_res,he]
    exact hu
  obtain ⟨w,hw⟩ := lift_cycle _ h ⟨_,hr⟩
  refine ⟨v - w.val,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hw.symm)
  change sectionD V K n (n+1) (v - w.val) = _
  rw [map_sub]
  exact (sub_eq_self.mpr w.property).trans he

theorem boundary_zero (h : Function.Injective (rho (part U V) K 0))
    (u : sectionCycles V K 0) (hu : u.val ∈ Relative (sheaf X K 0) U V) :
    Boundary U 0 u.val := by
  obtain ⟨v,hv⟩ := class_kernel _ (class_zero_of_relative h u hu)
  have he : (complex X K).d (0-1) 0 = 0 := (complex X K).shape _ _ (by simp)
  have hz : u.val = 0 := (congrArg Subtype.val hv.symm).trans
    (congrArg (fun m => m.hom.app (op V) v) he)
  exact ⟨0,(Relative _ _ _).zero_mem,(map_zero _).trans hz.symm⟩

end Node.Purity

end
end ConjectureE.GeometricCohomology
