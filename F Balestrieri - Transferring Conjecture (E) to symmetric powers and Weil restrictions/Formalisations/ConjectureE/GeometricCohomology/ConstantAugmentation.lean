import ConjectureE.GeometricCohomology.CochainExactness
import ConjectureE.GeometricCohomology.LowDirectImages

/-! # The augmentation by the constant coefficient sheaf -/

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

abbrev constCochain (V : Opens X) (K : Type) [Field K] :
    K →ₗ[K] localCochain V K 0 :=
  (LinearMap.id : K →ₗ[K] K).smulRight (constZero (Sing (space (V : Set X))) (1 : K)).val

theorem const_apply (a : K) (σ : (Sing (space (V : Set X))) _⦋0⦌) :
    constCochain V K a (simplex (Sing (space (V : Set X))) σ) = a := by
  let P := Sing (space (V : Set X))
  change a * (assign P (fun _ : P _⦋0⦌ => (1 : K)) (simplex P σ)) = _
  rw [assign_simplex,mul_one]

theorem shrink_const (i : W ≤ V) (a : K) :
    shrink i K 0 (constCochain V K a) = constCochain W K a := by
  apply simplex_ext (P := Sing (space (W : Set X)))
  intro σ
  exact (cut_apply (incl i) _ σ).trans ((const_apply a _).trans (const_apply a σ).symm)

def augRaw (X : TopCat.{0}) (K : Type) [Field K] :
    Direct.trivialPresheaf X K ⟶ cochains X K 0 where
  app V := ModuleCat.ofHom (constCochain V.unop K)
  naturality := by
    intro V W i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (shrink_const (K := K) i.unop.le a).symm

abbrev aug (X : TopCat.{0}) (K : Type) [Field K] :
    Direct.coeffs X K ⟶ sheaf X K 0 :=
  (makeSheaf X K).map (augRaw X K)

abbrev scalar (x : X) (K : Type) [Field K] :
    K →ₗ[K] Extension.stalk (Direct.coeffs X K) x :=
  ((Direct.trivialPresheaf X K).germ ⊤ x True.intro ≫
    (stalkFunctor (ModuleCat K) x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      (Direct.trivialPresheaf X K))).hom

theorem scalar_bijective (x : X) (K : Type) [Field K] : Function.Bijective (scalar x K) := by
  let g := (Direct.trivialPresheaf X K).germ ⊤ x True.intro
  let u := (stalkFunctor (ModuleCat K) x).map (CategoryTheory.toSheafify
    (Opens.grothendieckTopology X) (Direct.trivialPresheaf X K))
  letI : IsIso g := Direct.trivial_stalk K x
  letI : IsIso u := stalkFunctor_map_unit_toSheafify_isIso x _ _
  exact (ConcreteCategory.isIso_iff_bijective (g ≫ u)).mp inferInstance

theorem aug_scalar (a : K) (x : X) :
    (stalkMap (aug X K) x).hom (scalar x K a) =
      fullGerm x K 0 (constCochain ⊤ K a) := by
  let u := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (Direct.trivialPresheaf X K)
  let v := (stalkFunctor (ModuleCat K) x).map u
  have he : v ≫ stalkMap (aug X K) x =
      (stalkFunctor (ModuleCat K) x).map (augRaw X K) ≫ unitStalk x K 0 :=
    ((stalkFunctor (ModuleCat K) x).map_comp u _).symm.trans
      ((congrArg (stalkFunctor (ModuleCat K) x).map
        (CategoryTheory.toSheafify_naturality _ (augRaw X K)).symm).trans
          (CategoryTheory.Functor.map_comp _ _ _))
  change (v ≫ stalkMap (aug X K) x) ((Direct.trivialPresheaf X K).germ ⊤ x True.intro a) = _
  rw [he,ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply]
  exact (germ_apply (V := ⊤) (x := x) True.intro (constCochain ⊤ K a)).symm

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
