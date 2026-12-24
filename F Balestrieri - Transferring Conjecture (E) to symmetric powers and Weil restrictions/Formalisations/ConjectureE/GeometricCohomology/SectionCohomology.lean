import ConjectureE.GeometricCohomology.SingularResolution

/-! # Cohomology classes of sections on an arbitrary open -/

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

abbrev localCycles (V : Opens X) (K : Type) [Field K] (n : ℕ) :=
  cocycles (chains (space (V : Set X))) K n

abbrev sectionCycles (V : Opens X) (K : Type) [Field K] (n : ℕ) :=
  LinearMap.ker (sectionD V K n (n+1))

abbrev localClasses (V : Opens X) (K : Type) [Field K] (n : ℕ) :=
  Singular (space (V : Set X)) K n

def cycleSection (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    localCycles V K n →ₗ[K] sectionCycles V K n :=
  ((sectionMap V K n).domRestrict _).codRestrict _ (fun u => by
    apply LinearMap.mem_ker.mpr
    change sectionD V K n (n+1) (sectionMap V K n u.val) = 0
    rw [section_d,show differential V K n (n+1) u.val = 0 from u.property,map_zero])

/-- Lift a closed sheaf section to an honest singular cocycle by
correcting the differential inside the sheafification kernel. -/
theorem cycles_surjective [MetrizableSpace X] (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (cycleSection V K n) := by
  intro s
  obtain ⟨u,hu⟩ := sections_surjective V K n s.val
  have hd : sectionMap V K (n+1) (deriv u) = 0 := by
    rw [show deriv u = differential V K n (n+1) u by rfl,← section_d,hu]
    exact s.property
  obtain ⟨v,hv,he⟩ := kernel_exact hd (d_d u (n+1) _)
  have hc : differential V K n (n+1) (u-v) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  refine ⟨⟨u-v,hc⟩,Subtype.ext ?_⟩
  change sectionMap V K n (u-v) = s.val
  rw [map_sub,hu,hv,sub_zero]

theorem trivial_cycle {u : localCycles V K n} (hu : cycleSection V K n u = 0) : cls u = 0 := by
  have he : sectionMap V K n u.val = 0 := congrArg Subtype.val hu
  cases n with
  | zero =>
    have hz : u = 0 := Subtype.ext (kernel_zero he)
    rw [hz,cls,map_zero]
  | succ n =>
    obtain ⟨v,_,hv⟩ := kernel_exact he u.property
    exact (cls_zero u).mpr ⟨v,hv⟩

variable [MetrizableSpace X]

def classOfSection (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    sectionCycles V K n →ₗ[K] localClasses V K n :=
  let q := cycleSection V K n
  let m := (boundaries (chains (space (V : Set X))) K n).mkQ
  (q.ker.liftQ m (fun _ hu => trivial_cycle hu)).comp
    (q.quotKerEquivOfSurjective (cycles_surjective V K n)).symm.toLinearMap

theorem class_cycle (u : localCycles V K n) :
    classOfSection V K n (cycleSection V K n u) = cls u := by
  let q := cycleSection V K n
  let e := q.quotKerEquivOfSurjective (cycles_surjective V K n)
  have he : e.symm (q u) = Submodule.Quotient.mk u :=
    e.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  rw [classOfSection,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [show e.symm (q u) = _ from he,Submodule.liftQ_apply]

theorem class_surjective (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (classOfSection V K n) := by
  intro z
  obtain ⟨u,rfl⟩ := (boundaries (chains (space (V : Set X))) K n).mkQ_surjective z
  exact ⟨_,class_cycle (V := V) u⟩

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
