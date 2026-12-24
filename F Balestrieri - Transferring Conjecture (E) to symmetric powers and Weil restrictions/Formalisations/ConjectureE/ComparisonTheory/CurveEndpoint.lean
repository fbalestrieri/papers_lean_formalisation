import ConjectureE.ComparisonTheory.CurveHomotopy
import ConjectureE.ComparisonTheory.CurveChart

/-! # The two endpoint charts of a lifted contraction -/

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

def coord (y : Y) (hy : f (g y) ∈ U) : F := (b.e ⟨g y,hy⟩).2

def chart (a : C(V,U)) : C(V × F,X) :=
  ⟨fun p => (b.e.symm (a p.1,p.2)).val,(b.e.symm.continuous.comp
    ((a.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_val⟩

theorem coord_recover (y : Y) (hy : f (g y) ∈ U) (t : U) (ht : t.val = f (g y)) :
    g y = (b.e.symm (t,b.coord g y hy)).val := by
  let z : over f U := ⟨g y,hy⟩
  have he : t = (b.e z).1 := Subtype.ext (ht.trans (b.fst z).symm)
  change z.val = (b.e.symm (t,(b.e z).2)).val
  rw [he,Prod.mk.eta,b.e.symm_apply_apply]

theorem coord_read (a : C(V,U)) (z : Motion.domain g (b.chart a)) :
    f (g z.val.2) = (a z.val.1.1).val :=
  (congrArg f z.property).trans (b.inv _ _)

theorem coord_back (a : C(V,U)) (z : Motion.domain g (b.chart a))
    (h : f (g z.val.2) ∈ U) : b.coord g z.val.2 h = z.val.1.2 := by
  have e : (⟨g z.val.2,h⟩ : over f U) = b.e.symm (a z.val.1.1,z.val.1.2) :=
    Subtype.ext z.property
  rw [coord,e,b.e.apply_symm_apply]

def whole (i : V ⊆ U) : over (g ≫ f) V ≃ₜ Motion.domain g (b.chart (incl i).hom) where
  toFun z := ⟨((⟨f (g z.val),z.property⟩,b.coord g z.val (i z.property)),z.val),
    b.coord_recover g z.val (i z.property) _ rfl⟩
  invFun z := ⟨z.val.2,Eq.mpr (congrArg (· ∈ V) (b.coord_read g (incl i).hom z))
    z.val.1.1.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Prod.ext
    (Subtype.ext (b.coord_read g (incl i).hom z))
    (b.coord_back g (incl i).hom z _)) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ((Continuous.prodMk ?_ ?_).prodMk continuous_subtype_val) _
    · exact ((g ≫ f).hom.continuous.comp continuous_subtype_val).subtype_mk _
    · exact (b.e.continuous.comp ((g.hom.continuous.comp continuous_subtype_val).subtype_mk _)).snd
  continuous_invFun := continuous_subtype_val.snd.subtype_mk _

def centre (x : U) :
    Motion.domain g (b.chart (ContinuousMap.const V x)) ≃ₜ V × fibre (g ≫ f) x.val where
  toFun z := (z.val.1.1,⟨z.val.2,b.coord_read g (ContinuousMap.const V x) z⟩)
  invFun z :=
    let h : x.val = f (g z.2.val) := (show f (g z.2.val) = x.val from z.2.property).symm
    let hx : f (g z.2.val) ∈ U := h ▸ x.property
    ⟨((z.1,b.coord g z.2.val hx),z.2.val),b.coord_recover g z.2.val hx x h⟩
  left_inv z := Subtype.ext (Prod.ext (Prod.ext rfl
    (b.coord_back g (ContinuousMap.const V x) z _)) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk ((continuous_fst.prodMk ?_).prodMk continuous_snd.subtype_val) _
    exact (b.e.continuous.comp ((g.hom.continuous.comp continuous_snd.subtype_val).subtype_mk _)).snd

end Box
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
