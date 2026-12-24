import ConjectureE.ComparisonTheory.CurveChart
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # Constancy of fibrewise cohomology vanishing -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision Subdivision
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

theorem LocalProduct.basis [StronglyLocallyContractibleSpace B]
    (hf : LocalProduct f) {x : B} (hU : U ∈ 𝓝 x) (K : Type) [CommRing K] (k : ℕ) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ z (hz : z ∈ V),
      Function.Bijective (restrict (atPoint f hz) K k) := by
  obtain ⟨W,ho,hx,F,e,he⟩ := hf x
  obtain ⟨T,⟨ht,hc⟩,hi⟩ := (StronglyLocallyContractibleSpace.contractible_basis x).mem_iff.mp
    (inter_mem hU (ho.mem_nhds hx))
  let b : Box f W F := ⟨e,he⟩
  let c := b.narrow (show T ⊆ W from hi.trans Set.inter_subset_right)
  exact ⟨T,ht,hi.trans Set.inter_subset_left,fun z hz => c.bijective hz hc K k⟩

theorem over_eq (w : g ≫ f = q ≫ h) (z : Y) : f (g z) = h (q z) :=
  congrArg (fun m : Y ⟶ B => m z) w

def onTube (w : g ≫ f = q ≫ h) (i : P ⊆ h ⁻¹' U) : over q P ⟶ over f U :=
  TopCat.ofHom ⟨fun z => ⟨g z.val,Eq.mpr (congrArg (· ∈ U) (over_eq w z.val))
    (i z.property)⟩,
    (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem through_point (w : g ≫ f = q ≫ h) (i : P ⊆ h ⁻¹' U) {z : C} (hz : z ∈ P)
    (hu : Function.Surjective (restrict (atPoint f (show h z ∈ U from i hz)) K k))
    (hv : Function.Injective (restrict (atPoint q hz) K k)) :
    (∀ a, restrict (onFibre w z) K k a = 0) ↔
      ∀ a, restrict (onTube w i) K k a = 0 := by
  have he : atPoint q hz ≫ onTube w i =
      onFibre w z ≫ atPoint f (show h z ∈ U from i hz) := rfl
  constructor
  · intro H a
    apply hv
    rw [map_zero,← restrict_comp,he,restrict_comp,H]
  · intro H b
    obtain ⟨a,rfl⟩ := hu b
    rw [← restrict_comp,← he,restrict_comp,H,map_zero]

theorem spread [PreconnectedSpace C] {S : Set C}
    (local_eq : ∀ z, ∀ᶠ t in 𝓝 z, t ∈ S ↔ z ∈ S) (y : C) (h₁ : y ∈ S) :
    ∀ z, z ∈ S := by
  have hc : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz => ?_),
      isOpen_iff_mem_nhds.mpr fun z hz => ?_⟩
    · filter_upwards [local_eq z] with t ht using fun h => hz (ht.mp h)
    · filter_upwards [local_eq z] with t ht using ht.mpr hz
  exact fun z => show z ∈ S from (hc.eq_univ ⟨y,h₁⟩).symm ▸ Set.mem_univ z

theorem all_points [StronglyLocallyContractibleSpace B] [StronglyLocallyContractibleSpace C]
    [PreconnectedSpace C] (w : g ≫ f = q ≫ h)
    (hf : LocalProduct f) (hq : LocalProduct q)
    (y : C) (h₁ : ∀ a, restrict (onFibre w y) K k a = 0) :
    ∀ z, ∀ a, restrict (onFibre w z) K k a = 0 := by
  let S : Set C := {z | ∀ a, restrict (onFibre w z) K k a = 0}
  have local_eq (z : C) : ∀ᶠ t in 𝓝 z, t ∈ S ↔ z ∈ S := by
    obtain ⟨U,hu,_,H⟩ := hf.basis (x := h z) univ_mem K k
    obtain ⟨P,hp,i,G⟩ := hq.basis (x := z) (h.hom.continuous.continuousAt hu) K k
    have e (u : C) (hu : u ∈ P) := through_point w i hu (H _ (i hu)).surjective
      (G u hu).injective
    filter_upwards [hp] with t ht using (e t ht).trans (e z (mem_of_mem_nhds hp)).symm
  exact spread (S := S) local_eq y h₁

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
