import ConjectureE.ComparisonTheory.CurveEndpoint
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # Local triviality after a topological covering -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter Direct
open scoped unitInterval

variable {X Y B F : TopCat.{0}} {f : X ⟶ B} {g : Y ⟶ X} {U V : Set B}

open Excision

namespace Box

variable (b : Box f U F) (g : Y ⟶ X)

def along {a c : C(V,U)} (H : a.Homotopy c) : (b.chart a).Homotopy (b.chart c) :=
  ⟨⟨fun z => (b.e.symm (H (z.1,z.2.1),z.2.2)).val,(b.e.symm.continuous.comp
    ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd)).subtype_val⟩,
    fun z => congrArg (fun u => (b.e.symm (u,z.2)).val) (H.apply_zero z.1),
    fun z => congrArg (fun u => (b.e.symm (u,z.2)).val) (H.apply_one z.1)⟩

def through (hg : IsCoveringMap g) (i : V ⊆ U) (x : U)
    (H : (incl i).hom.Homotopy (ContinuousMap.const V x)) :
    Box (g ≫ f) V (fibre (g ≫ f) x.val) where
  e := (b.whole g i).trans ((Motion.move hg (b.along H)).trans (b.centre g x))
  fst _ := rfl

end Box

/-- Over a smaller open neighbourhood whose inclusion contracts
inside the trivializing set, lift the contraction through the covering. -/
theorem LocalProduct.cover (hf : LocalProduct f) (hg : IsCoveringMap g)
    (hb : LocallyContractibleSpace B) : LocalProduct (g ≫ f) := by
  intro y
  obtain ⟨U,hu,hy,F,e,he⟩ := hf y
  let b : Box f U F := ⟨e,he⟩
  obtain ⟨V,i,hv,x,⟨H⟩⟩ := hb y U (hu.mem_nhds hy)
  let c := b.through g hg (interior_subset.trans i) x
    (H.comp (ContinuousMap.Homotopy.refl (ContinuousMap.inclusion interior_subset)))
  exact ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hv,_,c.e,c.fst⟩

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
