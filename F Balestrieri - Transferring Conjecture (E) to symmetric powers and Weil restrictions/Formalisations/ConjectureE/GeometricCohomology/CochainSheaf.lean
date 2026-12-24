import ConjectureE.GeometricCohomology.SingularDirectImage
import ConjectureE.GeometricCohomology.InjectiveInterpolation
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Topology.Sheaves.Sheafify

/-! # The sheafification of singular cochains -/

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

abbrev localCochain (V : Opens X) (K : Type) [Field K] (n : ℕ) :=
  SC (space (V : Set X)) K n

abbrev shrink (i : W ≤ V) (K : Type) [Field K] (n : ℕ) :
    localCochain V K n →ₗ[K] localCochain W K n :=
  res (push (incl i)) K n

theorem shrink_id (u : localCochain V K n) : shrink le_rfl K n u = u := by
  change res (push (𝟙 (space (V : Set X)))) K n u = u
  rw [push,CategoryTheory.Functor.map_id]
  rfl

theorem shrink_comp {P : Opens X} (i : W ≤ V) (j : P ≤ W) (u : localCochain V K n) :
    shrink j K n (shrink i K n u) = shrink (le_trans j i) K n u := by
  change res (push (incl j)) K n (res (push (incl i)) K n u) =
    res (push (incl j ≫ incl i)) K n u
  rw [push,push,push,CategoryTheory.Functor.map_comp]
  rfl

theorem shrink_deriv (i : W ≤ V) (u : localCochain V K n) :
    deriv (shrink i K n u) = shrink i K (n+1) (deriv u) :=
  d_map (push (incl i)) (RingHom.id _) u _

def cochains (X : TopCat.{0}) (K : Type) [Field K] (n : ℕ) :
    X.Presheaf (ModuleCat.{0} K) where
  obj V := ModuleCat.of K (localCochain V.unop K n)
  map i := ModuleCat.ofHom (shrink i.unop.le K n)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext shrink_id)
  map_comp i j := ModuleCat.hom_ext (LinearMap.ext fun s => (shrink_comp i.unop.le j.unop.le s).symm)

abbrev sheaf (X : TopCat.{0}) (K : Type) [Field K] (n : ℕ) :
    X.Sheaf (ModuleCat.{0} K) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat K)).obj (cochains X K n)

abbrev unit (X : TopCat.{0}) (K : Type) [Field K] (n : ℕ) :
    cochains X K n ⟶ (sheaf X K n).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cochains X K n)

abbrev sectionMap (V : Opens X) (K : Type) [Field K] (n : ℕ) :
    localCochain V K n →ₗ[K] Extension.sections (sheaf X K n) V :=
  ((unit X K n).app (op V)).hom

abbrev toStalk (hx : x ∈ V) (K : Type) [Field K] (n : ℕ) :
    localCochain V K n →ₗ[K] Extension.stalk (sheaf X K n) x :=
  (Extension.germ _ hx).comp (sectionMap V K n)

abbrev unitStalk (x : X) (K : Type) [Field K] (n : ℕ) :=
  (stalkFunctor (ModuleCat K) x).map (unit X K n)

instance (x : X) (K : Type) [Field K] (n : ℕ) : IsIso (unitStalk x K n) :=
  stalkFunctor_map_unit_toSheafify_isIso x _ _

theorem germ_apply (hx : x ∈ V) (u : localCochain V K n) :
    toStalk hx K n u =
      (unitStalk x K n).hom ((cochains X K n).germ V x hx u) :=
  (stalkFunctor_map_germ_apply V x hx (unit X K n) u).symm

theorem germ_shrink (i : W ≤ V) (hx : x ∈ W) (u : localCochain V K n) :
    toStalk hx K n (shrink i K n u) = toStalk (i hx) K n u := by
  rw [germ_apply,germ_apply]
  exact congrArg (unitStalk x K n).hom ((cochains X K n).germ_res_apply (homOfLE i) x hx u)

theorem represent (s : Extension.stalk (sheaf X K n) x) :
    ∃ (V : Opens X) (hx : x ∈ V) (u : localCochain V K n), toStalk hx K n u = s := by
  obtain ⟨v,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (unitStalk x K n)).mp
    inferInstance).surjective s
  obtain ⟨V,hx,u,rfl⟩ := (cochains X K n).exists_germ_eq v
  exact ⟨V,hx,u,germ_apply hx u⟩

theorem germ_eq (hx : x ∈ V) (hy : x ∈ W) {u : localCochain V K n}
    {v : localCochain W K n} (he : toStalk hx K n u = toStalk hy K n v) :
    ∃ (P : Opens X) (_ : x ∈ P) (i : P ≤ V) (j : P ≤ W),
      shrink i K n u = shrink j K n v := by
  rw [germ_apply,germ_apply] at he
  have he' := ((ConcreteCategory.isIso_iff_bijective (unitStalk x K n)).mp
    inferInstance).injective he
  obtain ⟨P,hp,i,j,he''⟩ := (cochains X K n).germ_eq x hx hy u v he'
  exact ⟨P,hp,i.le,j.le,he''⟩

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
