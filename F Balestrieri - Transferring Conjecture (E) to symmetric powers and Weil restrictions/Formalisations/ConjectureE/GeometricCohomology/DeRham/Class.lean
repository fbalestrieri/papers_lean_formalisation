import ConjectureE.GeometricCohomology.DeRham.Correction

/-! # The de Rham class of a closed form -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

open Metric
variable [FiniteDimensional ℝ E]

open Node Node.Cohomology Node.Subdivision
variable [CompactSpace X] [T2Space X]

abbrev Closed (a : Atlas E X) (n : ℕ) := LinearMap.ker (d a ⊤ n)

def representative (u : Closed a n) : Local.Cycle X n :=
  (Local.correct (cochain_closed (u := u.val) u.property)).choose

theorem representative_at (u : Closed a n) (x : X) :
    Local.At (A := Local.cochains X n) x (cochain a n u.val) (representative u).val :=
  (Local.correct (cochain_closed (u := u.val) u.property)).choose_spec x

def classMap (a : Atlas E X) (n : ℕ) : Closed a n →ₗ[ℝ] Singular X ℝ n where
  toFun u := cls (representative u)
  map_add' u v := by
    rw [cls,cls,cls,← map_add]
    apply Local.cls_of_at
    intro x
    apply (representative_at (u+v) x).symm.trans
    have H := (representative_at u x).add (representative_at v x)
    change Local.At (A := Local.cochains X n) x (cochain a n (u.val + v.val)) _
    rw [map_add]
    exact H
  map_smul' c u := by
    rw [RingHom.id_apply,cls,cls,← map_smul]
    apply Local.cls_of_at
    intro x
    apply (representative_at (c • u) x).symm.trans
    change Local.At (A := Local.cochains X n) x (cochain a n (c • u.val)) _
    rw [map_smul]
    exact (representative_at u x).smul c

theorem class_representative (u : Closed a n) :
    cls (representative u) = classMap a n u := rfl

theorem class_iff_boundary (u : Closed a n) (v : Local.Cycle X n) :
    classMap a n u = cls v ↔ (Local.singular a.contractible).Boundary n
      (cochain a n u.val - v.val) := by
  let c := representative u - v
  have he (x : X) : Local.At (A := Local.cochains X n) x (cochain a n u.val - v.val) c.val :=
    (representative_at u x).sub (Local.At.refl _ _)
  rw [← sub_eq_zero,← class_representative,cls,cls,← map_sub,Local.cls_boundary a.contractible c]
  exact ⟨fun h => h.congr (fun x => (he x).symm),fun h => h.congr he⟩

theorem class_zero_iff (u : Closed a n) :
    classMap a n u = 0 ↔ (Local.smooth a).Boundary n u.val := by
  have he := class_iff_boundary u 0
  rw [cls,map_zero,Submodule.coe_zero,sub_zero] at he
  rw [he]
  refine ⟨(compare a).cycles_injective n u.val ?_,?_⟩
  · exact (Local.zero_form _).mpr u.property
  cases n with
  | zero =>
    intro h
    have hu := (Local.zero_form u.val).mp h
    rw [hu,map_zero]
    exact Local.Resolution.boundary_local (fun _ => Submodule.zero_mem _)
  | succ n =>
    rintro ⟨v,hv⟩
    have hw : u.val = d a ⊤ n v := sub_eq_zero.mp ((Local.zero_form _).mp hv)
    rw [hw]
    exact ⟨cochain a n v,(compare a).comm n v⟩

end DeRham

end
end ConjectureE.GeometricCohomology
