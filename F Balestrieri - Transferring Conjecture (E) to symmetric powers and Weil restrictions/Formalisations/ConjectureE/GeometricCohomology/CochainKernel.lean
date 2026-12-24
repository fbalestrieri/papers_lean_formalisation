import ConjectureE.GeometricCohomology.InjectiveCochains

/-! # The acyclic kernel of singular cochain sheafification -/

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

open Subdivision (Negligible Covers)

theorem sections_surjective [MetrizableSpace X] (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (sectionMap V K n) := by
  intro s
  obtain ⟨u,hu⟩ := interpolate_germs X K n V (fun _ hx => Extension.germ (sheaf X K n) hx s)
    (fun _ hx => ⟨V,hx,Set.Subset.rfl,s,fun _ _ => rfl⟩)
  refine ⟨shrink le_top K n u,section_ext (sheaf X K n) V _ _ ?_⟩
  intro x hx
  exact (germ_shrink (show V ≤ ⊤ from le_top) hx u).trans (hu x hx)

/-- The collection of subopens where the cochain vanishes. -/
def zero_opens (u : localCochain V K n) : Set (Set (space (V : Set X))) :=
  {S | ∃ (W : Opens X) (i : W ≤ V), shrink i K n u = 0 ∧ S = Set.range (incl i)}

theorem negligible (u : localCochain V K n) : Negligible (zero_opens u) u := by
  rintro σ ⟨_,⟨W,i,he,rfl⟩,hσ⟩
  exact (cut_zero_iff (incl_emb i) u).mp he σ hσ

theorem covers {u : localCochain V K n} (hu : sectionMap V K n u = 0) :
    Covers (zero_opens u) := by
  constructor
  · rintro _ ⟨W,i,_,rfl⟩
    exact (incl_open i W.isOpen).isOpen_range
  intro x
  have he : toStalk x.property K n u = toStalk x.property K n 0 := by
    rw [toStalk,LinearMap.comp_apply,hu,map_zero,map_zero]
  obtain ⟨W,hw,i,j,h⟩ := germ_eq _ _ he
  rw [map_zero] at h
  exact ⟨_,⟨W,i,h,rfl⟩,(incl_mem i x).mpr hw⟩

theorem kernel_zero {u : localCochain V K 0} (hu : sectionMap V K 0 u = 0) : u = 0 := by
  apply simplex_ext (P := Sing (space (V : Set X)))
  intro σ
  obtain ⟨S,hS,hx⟩ := (covers hu).2 (Subdivision.morph σ default)
  exact negligible u σ ⟨S,hS,fun t =>
    (Subsingleton.elim (default : Domain 0) (ULift.up t)) ▸ hx⟩

/-- Subdivision, with the same open cover for the cocycle and the
primitive, proves exactness of the entire kernel complex. -/
theorem kernel_exact {u : localCochain V K (n+1)} (hu : sectionMap V K (n+1) u = 0)
    (hd : deriv u = 0) : ∃ v : localCochain V K n, sectionMap V K n v = 0 ∧ deriv v = u := by
  obtain ⟨v,hv,he⟩ := (negligible u).exact (covers hu) hd
  refine ⟨v,section_ext (sheaf X K n) V _ _ ?_,he⟩
  intro x hx
  obtain ⟨_,⟨W,i,hw,rfl⟩,hx'⟩ := (covers hu).2 ⟨x,hx⟩
  have hz : shrink i K n v = 0 := (cut_zero_iff (incl_emb i) v).mpr fun σ hσ =>
    hv σ ⟨_,⟨W,i,hw,rfl⟩,hσ⟩
  have hy : x ∈ W := (incl_mem i ⟨x,hx⟩).mp hx'
  refine (germ_shrink i hy v).symm.trans ?_
  rw [hz,map_zero]
  exact (map_zero (Extension.germ (sheaf X K n) hx)).symm

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
