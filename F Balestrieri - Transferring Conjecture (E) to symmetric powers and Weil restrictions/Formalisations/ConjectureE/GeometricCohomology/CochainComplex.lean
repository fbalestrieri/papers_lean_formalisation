import ConjectureE.GeometricCohomology.CochainKernel
import Mathlib.Topology.Sheaves.Abelian

/-! # The cochain complex of sheaves and its differential -/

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

variable {a b c : ℕ}

abbrev differential (V : Opens X) (K : Type) [Field K] (a b : ℕ) :
    localCochain V K a →ₗ[K] localCochain V K b :=
  d (chains (space (V : Set X))) K a b

def presheafD (X : TopCat.{0}) (K : Type) [Field K] (a b : ℕ) :
    cochains X K a ⟶ cochains X K b where
  app V := ModuleCat.ofHom (differential V.unop K a b)
  naturality := by
    intro V W i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    exact d_map (push (incl i.unop.le)) (RingHom.id _) u b

def raw (X : TopCat.{0}) (K : Type) [Field K] :
    CochainComplex (X.Presheaf (ModuleCat.{0} K)) ℕ where
  X := cochains X K
  d := presheafD X K
  shape := by
    intro a b h
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro z
    change d (chains (space (V.unop : Set X))) K a b u z = 0
    rw [d_apply,(chains _).shape b a (by simpa using h),ModuleCat.hom_zero,
      LinearMap.zero_apply,map_zero]
  d_comp_d' := by
    intro a b c _ _
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    exact d_d (C := chains (space (V.unop : Set X))) (K := K) (a := a) u b c

abbrev makeSheaf (X : TopCat.{0}) (K : Type) [Field K] :
    X.Presheaf (ModuleCat.{0} K) ⥤ X.Sheaf (ModuleCat.{0} K) :=
  presheafToSheaf (Opens.grothendieckTopology X) _

instance additive (X : TopCat.{0}) (K : Type) [Field K] : (makeSheaf X K).Additive :=
  inferInstanceAs (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat K)).Additive

abbrev complex (X : TopCat.{0}) (K : Type) [Field K] :
    CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℕ :=
  ((makeSheaf X K).mapHomologicalComplex _).obj (raw X K)

abbrev sheafD (X : TopCat.{0}) (K : Type) [Field K] (a b : ℕ) :
    sheaf X K a ⟶ sheaf X K b :=
  (complex X K).d a b

abbrev sectionD (V : Opens X) (K : Type) [Field K] (a b : ℕ) :=
  ((sheafD X K a b).hom.app (op V)).hom

theorem section_d (u : localCochain V K a) (b : ℕ) :
    sectionD V K a b (sectionMap V K a u) =
      sectionMap V K b (differential V K a b u) :=
  congrArg (fun m => m u) (NatTrans.congr_app
    (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X) (presheafD X K a b)).symm (op V))

theorem germ_d (hx : x ∈ V) (u : localCochain V K a) (b : ℕ) :
    (stalkMap (sheafD X K a b) x).hom (toStalk hx K a u) =
      toStalk hx K b (differential V K a b u) := by
  refine (stalkFunctor_map_germ_apply V x hx (sheafD X K a b).hom
    (sectionMap V K a u)).trans ?_
  exact congrArg (Extension.germ _ hx) (section_d u b)

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
