import ConjectureE.GeometricCohomology.CochainPatch

/-! # Interpolation and injectivity of singular cochain sheaves -/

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

abbrev fullGerm (x : X) (K : Type) [Field K] (n : ℕ) :
    full X K n →ₗ[K] Extension.stalk (sheaf X K n) x :=
  toStalk (show x ∈ (⊤ : Opens X) from True.intro) K n

theorem section_locally_full (s : Extension.sections (sheaf X K n) V) (hx : x ∈ V) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ≤ V) (u : full X K n),
      ∀ y (hy : y ∈ W), fullGerm y K n u = Extension.germ (sheaf X K n) (i hy) s := by
  let F := (sheaf X K n).presheaf
  obtain ⟨P,hp,v,he⟩ := represent (Extension.germ (sheaf X K n) hx s)
  obtain ⟨u,rfl⟩ := shrink_surjective (show P ≤ ⊤ from le_top) K n v
  obtain ⟨W,hw,a,b,h'⟩ := F.germ_eq x hp hx
    (sectionMap P K n (shrink le_top K n u)) s he
  refine ⟨W,hw,b.le,u,?_⟩
  intro y hy
  exact (germ_shrink (show P ≤ ⊤ from le_top) (a.le hy) u).symm.trans
    ((F.germ_res_apply a y hy _).symm.trans
      ((congrArg (F.germ W y hy) h').trans (F.germ_res_apply b y hy _)))

theorem interpolate [MetrizableSpace X] {S : Set X} (hs : IsOpen S)
    (v : ∀ x ∈ S, Extension.stalk (sheaf X K n) x)
    (V : S → Opens X) (hv : ∀ i : S, i.val ∈ V i) (sub : ∀ i, (V i : Set X) ⊆ S)
    (u : S → full X K n)
    (hu : ∀ i y (hy : y ∈ V i), fullGerm y K n (u i) = v y (sub i hy)) :
    ∃ w : full X K n, ∀ x (hx : x ∈ S), fullGerm x K n w = v x hx := by
  classical
  obtain ⟨k,hk⟩ := finite_choices_open hs V hv
  let r : X → full X K n := fun y => if hy : y ∈ S then u (k ⟨y,hy⟩) else 0
  refine ⟨patch r,?_⟩
  intro x hx
  let a : S := ⟨x,hx⟩
  obtain ⟨J,W,hJ,hV,hw,i,hk'⟩ := hk a
  obtain ⟨P,hp,hx',he⟩ := common_shrink u (u a) hw hJ
    (fun j hj => (hu j x (hV j hj)).trans (hu a x (hv a)).symm)
  have he' : shrink (show P ≤ ⊤ from le_top) K n (patch r) = shrink le_top K n (u a) := by
    apply shrink_patch
    intro y hy
    rw [show r y = _ from dif_pos (i (hp hy))]
    exact he _ (hk' ⟨y,i (hp hy)⟩ (hp hy))
  exact (germ_shrink (show P ≤ ⊤ from le_top) hx' (patch r)).symm.trans
    ((congrArg (toStalk hx' K n) he').trans
      ((germ_shrink (show P ≤ ⊤ from le_top) hx' (u a)).trans (hu a x (hv a))))

theorem interpolate_germs (X : TopCat.{0}) [MetrizableSpace X] (K : Type) [Field K] (n : ℕ)
    (S : Set X) (v : ∀ x ∈ S, Extension.stalk (sheaf X K n) x)
    (local_rep : ∀ x ∈ S, ∃ (V : Opens X) (_ : x ∈ V) (i : (V : Set X) ⊆ S)
      (s : Extension.sections (sheaf X K n) V),
        ∀ y (hy : y ∈ V), Extension.germ (sheaf X K n) hy s = v y (i hy)) :
    ∃ u : full X K n, ∀ x (hx : x ∈ S), fullGerm x K n u = v x hx := by
  choose V hv i s h using fun x : S => local_rep x.val x.property
  have hs : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    mem_of_superset ((V ⟨x,hx⟩).isOpen.mem_nhds (hv _)) (i _)
  choose W hw j u hu using fun x => section_locally_full (s x) (hv x)
  exact interpolate hs v W hw (fun x => Set.Subset.trans (j x) (i x)) u
    (fun x y hy => (hu x y hy).trans (h x y (j x hy)))

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
