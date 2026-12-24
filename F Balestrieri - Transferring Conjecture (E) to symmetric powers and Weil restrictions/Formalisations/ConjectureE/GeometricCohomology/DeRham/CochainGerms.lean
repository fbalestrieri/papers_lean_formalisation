import ConjectureE.GeometricCohomology.DeRham.Cochains
import ConjectureE.GeometricCohomology.CochainComplex

/-! # Germs of global cochains and the singular cochain sheaves -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

open Lefschetz.Support Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial
variable {n m : ℕ}

open SingularSheaf
variable {U V : Opens X}

abbrev localize (U : Opens X) (n : ℕ) := cut (sub (U : Set X)) ℝ n

theorem localize_surjective (U : Opens X) (n : ℕ) :
    Function.Surjective (localize U n) :=
  extend_singular (emb _).injective ℝ n

theorem localize_shrink (h : V ≤ U) (u : SC X ℝ n) :
    shrink h ℝ n (localize U n u) = localize V n u := cut_sub h u

abbrev stalk (x : X) (n : ℕ) : SC X ℝ n →ₗ[ℝ] Extension.stalk (sheaf X ℝ n) x :=
  (fullGerm x ℝ n).comp (localize ⊤ n)

theorem stalk_localize (hx : x ∈ U) (u : SC X ℝ n) :
    toStalk hx ℝ n (localize U n u) = stalk x n u := by
  rw [← localize_shrink (show U ≤ ⊤ from le_top),germ_shrink]
  rfl

theorem stalk_surjective (x : X) (n : ℕ) :
    Function.Surjective (stalk x n) := by
  intro v
  obtain ⟨U,hx,u,rfl⟩ := represent v
  obtain ⟨w,rfl⟩ := localize_surjective U n u
  exact ⟨w,(stalk_localize hx w).symm⟩

theorem stalk_zero (u : SC X ℝ n) :
    u ∈ (cochains X n).van x ↔ stalk x n u = 0 := by
  rw [van_cochain,outside]
  constructor
  · rintro ⟨U,hU,hx,h⟩
    rw [← stalk_localize (show x ∈ (⟨U,hU⟩ : Opens X) from hx) u]
    rw [show localize ⟨U,hU⟩ n u = 0 from h,map_zero]
  · intro h
    have he : fullGerm x ℝ n (localize ⊤ n u) = fullGerm x ℝ n 0 :=
      h.trans (map_zero _).symm
    obtain ⟨U,hx,i,j,e⟩ := germ_eq _ _ he
    rw [localize_shrink,map_zero] at e
    exact ⟨U,U.isOpen,hx,e⟩

theorem stalk_eq (u v : SC X ℝ n) :
    At (A := cochains X n) x u v ↔ stalk x n u = stalk x n v := by
  rw [At,stalk_zero,map_sub,sub_eq_zero]

theorem stalk_d (x : X) (u : SC X ℝ n) :
    (stalkMap (sheafD X ℝ n (n+1)) x).hom (stalk x n u) = stalk x (n+1) (deriv u) := by
  rw [stalk,LinearMap.comp_apply,fullGerm,germ_d]
  exact congrArg (fullGerm x ℝ (n+1)) (cut_deriv _ _).symm

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
