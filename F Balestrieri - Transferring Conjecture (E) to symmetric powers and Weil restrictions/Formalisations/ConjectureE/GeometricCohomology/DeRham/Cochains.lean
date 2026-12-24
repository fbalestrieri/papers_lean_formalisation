import ConjectureE.GeometricCohomology.DeRham.ShiftMap
import ConjectureE.GeometricCohomology.CupSupport

/-! # Singular cochains as local linear data -/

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

def cochains (X : TopCat.{0}) (n : ℕ) : Term X where
  carrier := SC X ℝ n
  van x :=
    { carrier := {u | x ∉ supp u}
      zero_mem' := by change x ∉ supp (0 : SC X ℝ n); rw [supp_zero]; exact Set.notMem_empty _
      add_mem' := fun {a b} ha hb h => (supp_add a b h).elim ha hb
      smul_mem' := fun c a ha h => ha (supp_smul c a h) }
  near := fun {_} {u} h => (closed u).isOpen_compl.eventually_mem h

theorem van_cochain (u : SC X ℝ n) :
    u ∈ (cochains X n).van x ↔ x ∉ supp u := Iff.rfl

theorem cochain_local (X : TopCat.{0}) (n : ℕ) :
    LocalMap (A := cochains X n) (B := cochains X (n+1)) (Cohomology.d (chains X) ℝ n (n+1)) :=
  fun _ u hu h => hu (supp_deriv u h)

def weight (g : X → ℝ) (n : ℕ) : cochains X n →ₗ[ℝ] cochains X n where
  toFun := fun (u : SC X ℝ n) => assign (Sing X) (fun σ =>
    g (morph σ (ULift.up (vertices n 0))) * u (simplex (Sing X) σ))
  map_add' u v := by
    apply simplex_ext (P := Sing X)
    intro σ
    rw [LinearMap.add_apply,assign_simplex,assign_simplex,assign_simplex,← mul_add]
    rfl
  map_smul' c u := by
    apply simplex_ext (P := Sing X)
    intro σ
    rw [LinearMap.smul_apply,assign_simplex,assign_simplex,LinearMap.smul_apply]
    exact mul_left_comm _ _ _

theorem weight_eval (g : X → ℝ) (u : SC X ℝ n) (σ : (Sing X) _⦋n⦌) :
    (show SC X ℝ n from weight g n u) (simplex (Sing X) σ) =
      g (morph σ (ULift.up (vertices n 0))) * u (simplex (Sing X) σ) :=
  assign_simplex _ _ _

theorem weight_local (g : X → ℝ) (n : ℕ) : LocalMap (weight g n) := by
  intro y u hu
  obtain ⟨U,hU,hy,h⟩ := outside.mp hu
  refine outside.mpr ⟨U,hU,hy,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  rw [weight_eval,(vanishes_iff _ _).mp h σ hσ,mul_zero]

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
