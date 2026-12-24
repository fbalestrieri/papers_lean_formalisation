import ConjectureE.GeometricCohomology.SingularPurityPair

/-! # From local to global restriction isomorphisms -/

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

variable {m : ℕ} [MetrizableSpace X]

def GoodPair (U V : Opens X) (K : Type) [Field K] (m : ℕ) : Prop :=
  (∀ n ≤ m, Function.Injective (rho (part U V) K n)) ∧
  ∀ n < m, Function.Surjective (rho (part U V) K n)

def GoodLocally (U : Opens X) (K : Type) [Field K] (m : ℕ) : Prop :=
  ∀ (V : Opens X) (x : X), x ∈ V →
    ∃ (W : Opens X) (_ : x ∈ W) (_ : W ≤ V), GoodPair U W K m

theorem GoodPair.boundary (h : GoodPair U V K m) (hn : n ≤ m)
    (u : sectionCycles V K n) (hu : u.val ∈ Relative (sheaf X K n) U V) :
    Boundary U n u.val := by
  cases n with
  | zero => exact boundary_zero (h.1 _ hn) u hu
  | succ n =>
    exact boundary_succ (h.2 _ hn) u hu (class_zero_of_relative (h.1 _ hn) u hu)

theorem GoodLocally.exact (h : GoodLocally U K m) (hn : n ≤ m) : LocallyExact U K n := by
  intro V u hu he x hx
  obtain ⟨W,hw,i,hW⟩ := h V x hx
  refine ⟨W,hw,i,?_⟩
  let v : sectionCycles V K n := ⟨u,he⟩
  exact hW.boundary hn (restrictCycles i K n v) (relative_res i hu)

theorem global_boundary (h : ∀ n' ≤ n, LocallyExact U K n') (u : sectionCycles V K n)
    (hu : u.val ∈ Relative (sheaf X K n) U V) : Boundary U n u.val :=
  boundary_of_exact (fun j hj => h j hj.le) hu (h n le_rfl V u.val hu u.property)

theorem rho_injective (h : ∀ n' ≤ n, LocallyExact U K n') (V : Opens X) :
    Function.Injective (rho (part U V) K n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨u,rfl⟩ := class_surjective V K n z
  rw [rho,← class_restrict] at hz
  obtain ⟨w,hw⟩ := class_kernel _ hz
  obtain ⟨v,rfl⟩ := section_surjective (part U V) K (n-1) w
  have he : (u - coboundary V K n v).val ∈ Relative (sheaf X K n) U V := by
    apply LinearMap.mem_ker.mpr
    change Extension.res (sheaf X K n) (part U V) (u.val - sectionD V K (n-1) n v) = 0
    rw [map_sub,← section_d_res]
    exact sub_eq_zero.mpr (congrArg Subtype.val hw.symm)
  obtain ⟨t,_,ht⟩ := global_boundary h _ he
  have ht' : coboundary V K n t = u - coboundary V K n v := Subtype.ext ht
  have h' := class_coboundary (n := n) t
  rwa [ht',map_sub,class_coboundary,sub_zero] at h'

theorem rho_surjective (h : ∀ n' ≤ n+1, LocallyExact U K n') (V : Opens X) :
    Function.Surjective (rho (part U V) K n) := by
  intro z
  obtain ⟨u,rfl⟩ := class_surjective (V ⊓ U) K n z
  obtain ⟨v,hv⟩ := section_surjective (part U V) K n u.val
  have he : (coboundary V K (n+1) v).val ∈ Relative (sheaf X K (n+1)) U V := by
    change Extension.res (sheaf X K (n+1)) (part U V) (sectionD V K n (n+1) v) = 0
    rw [← section_d_res,hv]
    exact u.property
  obtain ⟨w,hw,hw'⟩ := global_boundary h _ he
  change sections (sheaf X K n) V at w
  have hd : sectionD V K n (n+1) (v-w) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hw'.symm
  let t : sectionCycles V K n := ⟨v-w,hd⟩
  have ht : restrictCycles (part U V) K n t = u := by
    apply Subtype.ext
    change Extension.res (sheaf X K n) (part U V) (v-w) = u.val
    rw [map_sub,hv,show Extension.res (sheaf X K n) (part U V) w = 0 from hw,sub_zero]
  refine ⟨classOfSection V K n t,?_⟩
  rw [rho,← class_restrict,ht]

theorem GoodLocally.pair (h : GoodLocally U K m) (V : Opens X) : GoodPair U V K m :=
  ⟨fun _ hn => rho_injective (fun _ hj => h.exact (hj.trans hn)) V,
    fun _ hn => rho_surjective (fun _ hj => h.exact (hj.trans hn)) V⟩

end Node.Purity

end
end ConjectureE.GeometricCohomology
