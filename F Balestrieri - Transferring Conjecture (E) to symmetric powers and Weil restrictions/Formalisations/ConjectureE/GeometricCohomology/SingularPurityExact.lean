import ConjectureE.GeometricCohomology.SingularPurityExtension

/-! # A local exactness criterion for cohomology with supports -/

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

def Boundary (U : Opens X) (n : ℕ) {V : Opens X} (u : sections (sheaf X K n) V) : Prop :=
  ∃ v : sections (sheaf X K (n-1)) V, v ∈ Relative (sheaf X K (n-1)) U V ∧
    sectionD V K (n-1) n v = u

def ExactAt (U : Opens X) (n : ℕ) {V : Opens X} (u : sections (sheaf X K n) V)
    (x : X) : Prop :=
  ∃ (W : Opens X) (_ : x ∈ W) (i : W ≤ V),
    Boundary U n (Extension.res (sheaf X K n) i u)

def LocallyExact (U : Opens X) (K : Type) [Field K] (n : ℕ) : Prop :=
  ∀ (V : Opens X) (u : sections (sheaf X K n) V),
    u ∈ Relative (sheaf X K n) U V → sectionD V K n (n+1) u = 0 →
      ∀ x ∈ V, ExactAt U n u x

/-- A linear projection killing relative boundaries and preserving the
relative cohomology class. It is defined on ambient cochain sheaves,
so its restrictions automatically preserve supports. -/
structure Projects (U : Opens X) (p : sheaf X K n ⟶ sheaf X K n) : Prop where
  vanish : ∀ (V : Opens X) (u : sections (sheaf X K n) V),
    Boundary U n u → atOpen p V u = 0
  correction : ∀ (V : Opens X) (u : sections (sheaf X K n) V),
    u ∈ Relative (sheaf X K n) U V → Boundary U n (u - atOpen p V u)

theorem Projects.zero {p : sheaf X K n ⟶ sheaf X K n}
    (hp : Projects U p) {u : sections (sheaf X K n) V}
    (h : ∀ x ∈ V, ExactAt U n u x) : atOpen p V u = 0 := by
  apply section_ext (sheaf X K n) V
  intro x hx
  obtain ⟨W,hw,i,hb⟩ := h x hx
  have he : Extension.res (sheaf X K n) i (atOpen p V u) = 0 := by
    rw [natural]
    exact hp.vanish W _ hb
  exact (Extension.germ_res i hw _).symm.trans
    ((congrArg (Extension.germ (sheaf X K n) hw) he).trans
      ((map_zero _).trans (map_zero _).symm))

theorem Projects.boundary {p : sheaf X K n ⟶ sheaf X K n}
    (hp : Projects U p) {u : sections (sheaf X K n) V}
    (hu : u ∈ Relative (sheaf X K n) U V)
    (h : ∀ x ∈ V, ExactAt U n u x) : Boundary U n u := by
  have he := hp.correction V u hu
  rwa [hp.zero h,sub_zero] at he

theorem projects_zero (U : Opens X) (K : Type) [Field K] :
    Projects U (𝟙 (sheaf X K 0)) := by
  constructor
  · rintro V _ ⟨v,_,rfl⟩
    have he : (complex X K).d (0-1) 0 = 0 := (complex X K).shape _ _ (by simp)
    exact congrArg (fun m => m.hom.app (op V) v) he
  intro V u _
  refine ⟨0,(Relative _ _ _).zero_mem,?_⟩
  change sectionD V K _ _ 0 = u - u
  rw [map_zero,sub_self]

end Node.Purity

end
end ConjectureE.GeometricCohomology
