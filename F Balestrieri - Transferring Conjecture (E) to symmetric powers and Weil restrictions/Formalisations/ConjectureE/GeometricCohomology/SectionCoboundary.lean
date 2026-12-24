import ConjectureE.GeometricCohomology.SectionCohomology

/-! # Restriction maps and coboundaries on sheaf sections -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.SingularSheaf

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {a b c : ℕ}

theorem section_res (i : W ≤ V) (u : localCochain V K n) :
    Extension.res (sheaf X K n) i (sectionMap V K n u) =
      sectionMap W K n (shrink i K n u) :=
  congrArg (fun m => m u) ((unit X K n).naturality (homOfLE i).op).symm

theorem section_d_res (i : W ≤ V) (s : Extension.sections (sheaf X K a) V) (b : ℕ) :
    sectionD W K a b (Extension.res (sheaf X K a) i s) =
      Extension.res (sheaf X K b) i (sectionD V K a b s) :=
  congrArg (fun m => m s) ((sheafD X K a b).hom.naturality (homOfLE i).op)

def restrictCycles (i : W ≤ V) (K : Type) [Field K] (n : ℕ) :
    sectionCycles V K n →ₗ[K] sectionCycles W K n :=
  ((Extension.res (sheaf X K n) i).domRestrict _).codRestrict _ (fun u => by
    apply LinearMap.mem_ker.mpr
    change sectionD W K n (n+1) (Extension.res (sheaf X K n) i u.val) = 0
    rw [section_d_res,show sectionD V K n (n+1) u.val = 0 from u.property,map_zero])

theorem restrict_cycle (i : W ≤ V) (u : localCycles V K n) :
    restrictCycles i K n (cycleSection V K n u) =
      cycleSection W K n (cycleMap (push (incl i)) (RingHom.id _) n u) :=
  Subtype.ext (section_res i u.val)

def coboundary (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    Extension.sections (sheaf X K (n-1)) V →ₗ[K] sectionCycles V K n :=
  (sectionD V K (n-1) n).codRestrict _ (fun s => by
    apply LinearMap.mem_ker.mpr
    have e := (complex X K).d_comp_d (n-1) n (n+1)
    exact congrArg (fun m => m.hom.app (op V) s) e)

theorem coboundary_section (u : localCochain V K (n-1)) :
    coboundary V K n (sectionMap V K (n-1) u) =
      cycleSection V K n (intoCycles _ _ n u) := Subtype.ext (section_d u n)

variable [MetrizableSpace X]

theorem class_restrict (i : W ≤ V) (s : sectionCycles V K n) :
    classOfSection W K n (restrictCycles i K n s) =
      restrict (incl i) K n (classOfSection V K n s) := by
  obtain ⟨u,rfl⟩ := cycles_surjective V K n s
  rw [restrict_cycle,class_cycle,class_cycle]
  rfl

theorem class_coboundary (s : Extension.sections (sheaf X K (n-1)) V) :
    classOfSection V K n (coboundary V K n s) = 0 := by
  obtain ⟨u,rfl⟩ := sections_surjective V K (n-1) s
  rw [coboundary_section,class_cycle]
  exact (cls_zero _).mpr ⟨u,rfl⟩

theorem class_kernel (s : sectionCycles V K n) (hs : classOfSection V K n s = 0) :
    ∃ t, coboundary V K n t = s := by
  obtain ⟨u,rfl⟩ := cycles_surjective V K n s
  rw [class_cycle,cls_zero] at hs
  obtain ⟨v,hv⟩ := hs
  exact ⟨sectionMap V K (n-1) v,(coboundary_section (n := n) v).trans
    (congrArg (cycleSection V K n) (Subtype.ext hv))⟩

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
