import ConjectureE.GeometricCohomology.SingularPurityExact

/-! # Induction on cochain degree with supports -/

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

theorem step {p : sheaf X K n ⟶ sheaf X K n} (hp : Projects U p)
    {t : sheaf X K (n+1) ⟶ sheaf X K n}
    (ht : ∀ (V : Opens X) (u : sections (sheaf X K n) V), u ∈ Relative (sheaf X K n) U V →
      atOpen t V (sectionD V K n (n+1) u) = atOpen p V u) :
    Projects U (𝟙 _ - t ≫ sheafD X K n (n+1)) := by
  constructor
  · rintro V _ ⟨v,hv,rfl⟩
    change sectionD V K n (n+1) v - sectionD V K n (n+1)
      (atOpen t V (sectionD V K n (n+1) v)) = 0
    rw [ht _ _ hv,← map_sub]
    obtain ⟨w,_,hw⟩ := hp.correction V v hv
    rw [← hw]
    exact congrArg (fun m => m.hom.app (op V) w) ((complex X K).d_comp_d (n-1) n (n+1))
  intro V u hu
  refine ⟨atOpen t V u,relative_map t hu,?_⟩
  change sectionD V K n (n+1) (atOpen t V u) =
    u - (u - sectionD V K n (n+1) (atOpen t V u))
  rw [sub_sub_cancel]

variable [MetrizableSpace X]

theorem projects_succ {p : sheaf X K n ⟶ sheaf X K n} (hp : Projects U p)
    (h : LocallyExact U K n) :
    ∃ q : sheaf X K (n+1) ⟶ sheaf X K (n+1), Projects U q := by
  have hi : Interpolates (sheaf X K n) := by
    intro S v h
    obtain ⟨u,hu⟩ := interpolate_germs X K n S v h
    exact ⟨sectionMap ⊤ K n u,hu⟩
  obtain ⟨t,ht⟩ := relative_extension (U := U) (sheafD X K n (n+1)) p hi
    (fun V u hu he => hp.zero (h V u hu he))
  exact ⟨_,step hp (t := t) ht⟩

theorem projects_of_exact (h : ∀ j < n, LocallyExact U K j) :
    ∃ p : sheaf X K n ⟶ sheaf X K n, Projects U p := by
  induction n with
  | zero => exact ⟨_,projects_zero _ _⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (fun j hj => h j (by omega))
    exact projects_succ hp (h n (by omega))

theorem boundary_of_exact (h : ∀ j < n, LocallyExact U K j)
    {u : sections (sheaf X K n) V} (hu : u ∈ Relative (sheaf X K n) U V)
    (he : ∀ x ∈ V, ExactAt U n u x) : Boundary U n u := by
  obtain ⟨_,hp⟩ := projects_of_exact h
  exact hp.boundary hu he

end Node.Purity

end
end ConjectureE.GeometricCohomology
