import Transfer.RelativeModel
import ConjectureEGeometry.WeilSplitProduct

/-! # The factors of a relative Weil restriction over a splitting field

The base and the test scheme need not be fields. This lets us use the
same argument for finite flatness and for the geometric fibres.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles WeilEvaluation
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

variable {Ω J : Type} [Field Ω] [Algebra k Ω] (e : Ω ⊗[k] K ≃ₐ[Ω] (J → Ω))
    {d : D ⟶ Spec (.of k)} {f : Z ⟶ scalarExtension K d} (M : Model d f)
    (t : T ⟶ Spec (.of Ω)) (a : T ⟶ D) (ha : a ≫ d = t ≫ scalarMap (k := k) Ω)

def branch (j : J) : T ⟶ scalarExtension K d :=
  component e t j ≫ relativeMap K d a ha

@[reassoc] theorem branch_projection (j : J) :
    branch e t a ha j ≫ extensionProjection K d = a := by
  rw [branch,Category.assoc,relativeMap_projection,component_projection_assoc]

@[reassoc] theorem branch_structure (j : J) :
    branch e t a ha j ≫ extensionStructure K d = t ≫ rho e j := by
  rw [branch,Category.assoc,relativeMap_structure,component_structure]

theorem branch_unique (j : J) (u : T ⟶ scalarExtension K d)
    (hu : u ≫ extensionProjection K d = a) (hv : u ≫ extensionStructure K d = t ≫ rho e j) :
    u = branch e t a ha j :=
  pullback.hom_ext (hu.trans (branch_projection ..).symm) (hv.trans (branch_structure ..).symm)

theorem branch_precomp (z : S ⟶ T) (j : J) :
    z ≫ branch e t a ha j = branch e (z ≫ t) (z ≫ a)
      (by rw [Category.assoc,ha,Category.assoc]) j :=
  branch_unique _ _ _ _ _ _ (by rw [Category.assoc,branch_projection])
    (by rw [Category.assoc,branch_structure,Category.assoc])

theorem branch_over (x : T ⟶ M.obj) (hx : x ≫ M.r = a) (j : J) :
    branch e t x (d := M.r ≫ d) (by rw [← Category.assoc,hx,ha]) j ≫ M.ev ≫ f =
      branch e t a ha j := by
  rw [M.triangle]
  apply branch_unique
  · rw [Category.assoc,relativeMap_projection,branch_projection_assoc,hx]
  rw [Category.assoc,relativeMap_structure,branch_structure]

variable [Finite J]

theorem split_lift (w : J → (T ⟶ Z)) (hw : ∀ j, w j ≫ f = branch e t a ha j) :
    ∃ (x : T ⟶ M.obj) (hx : x ≫ M.r = a), ∀ j,
      branch e t x (d := M.r ≫ d) (by rw [← Category.assoc,hx,ha]) j ≫ M.ev = w j := by
  let c := componentColimit e t
  let g := Cofan.IsColimit.desc c w
  have hc : g ≫ f = relativeMap K d a ha := by
    apply Cofan.IsColimit.hom_ext c
    intro j
    exact (Cofan.IsColimit.fac_assoc c w j f).trans (hw j)
  obtain ⟨x,⟨hx,he⟩,_⟩ := M.represents (s := t ≫ scalarMap (k := k) Ω) ⟨a,ha⟩ g hc
  refine ⟨x.val,hx,fun j => ?_⟩
  change (component e t j ≫ (extend K x).val) ≫ M.ev = _
  rw [Category.assoc,he]
  exact Cofan.IsColimit.fac c w j

theorem split_ext (x y : T ⟶ M.obj) (hx : x ≫ M.r = a) (hy : y ≫ M.r = a)
    (h : ∀ j,
      branch e t x (d := M.r ≫ d) (by rw [← Category.assoc,hx,ha]) j ≫ M.ev =
      branch e t y (d := M.r ≫ d) (by rw [← Category.assoc,hy,ha]) j ≫ M.ev) : x = y := by
  let x' : OverHom (t ≫ scalarMap (k := k) Ω) (M.r ≫ d) :=
    ⟨x,by rw [← Category.assoc,hx,ha]⟩
  let y' : OverHom (t ≫ scalarMap (k := k) Ω) (M.r ≫ d) :=
    ⟨y,by rw [← Category.assoc,hy,ha]⟩
  let w := (extend K x').val ≫ M.ev
  have hw : w ≫ f = relativeMap K d a ha := by
    apply Cofan.IsColimit.hom_ext (componentColimit e t)
    intro j
    change component e t j ≫ (extend K x').val ≫ M.ev ≫ f = _
    rw [← Category.assoc]
    exact branch_over e M t a ha x hx j
  have hxy : (extend K y').val ≫ M.ev = w := by
    apply Cofan.IsColimit.hom_ext (componentColimit e t)
    intro j
    exact ((Category.assoc ..).symm.trans (h j).symm).trans (Category.assoc ..)
  have ex := M.represents (s := t ≫ scalarMap (k := k) Ω) ⟨a,ha⟩ w hw
  exact congrArg Subtype.val (ex.unique (y₁ := x') (y₂ := y') ⟨hx,rfl⟩ ⟨hy,hxy⟩)

end ConjectureE.Transfer.Weil.Relative
