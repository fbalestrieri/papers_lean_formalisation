import ConjectureE.GeometricCohomology.DeRham.Cutoff

/-! # Local linear data on a space and the first Godement quotient -/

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

/-- We record sections before dividing by the sections with zero germ
everywhere. For singular cochains this distinction matters. -/
structure Term (X : TopCat.{0}) where
  carrier : Type
  [add : AddCommGroup carrier]
  [module : Module ℝ carrier]
  van : X → Submodule ℝ carrier
  near : ∀ {x : X} {v : carrier}, v ∈ van x → ∀ᶠ y in 𝓝 x, v ∈ van y

attribute [instance] Term.add Term.module
instance : CoeSort (Term X) Type := ⟨Term.carrier⟩

variable {A B C : Term X}

def At (x : X) (u v : A) := u - v ∈ A.van x

def Zero (u : A) := ∀ x : X, u ∈ A.van x

theorem At.refl (x : X) (u : A) : At x u u := by
  rw [At,sub_self]
  exact (A.van x).zero_mem

theorem At.symm {u v : A} (h : At x u v) : At x v u := by
  rw [At,← neg_sub]
  exact (A.van x).neg_mem h

theorem At.trans {u v w : A} (h : At x u v) (g : At x v w) : At x u w := by
  rw [At,← sub_add_sub_cancel u v w]
  exact (A.van x).add_mem h g

theorem At.near {u v : A} (h : At x u v) : ∀ᶠ y in 𝓝 x, At y u v :=
  A.near h

theorem At.zero {u v : A} (h : At x u v) (hv : v ∈ A.van x) : u ∈ A.van x :=
  ((A.van x).sub_mem_iff_left hv).mp h

theorem At.add {u v w t : A} (h : At x u v) (g : At x w t) : At x (u+w) (v+t) := by
  rw [At,add_sub_add_comm]
  exact (A.van x).add_mem h g

theorem At.smul (c : ℝ) {u v : A} (h : At x u v) : At x (c • u) (c • v) := by
  rw [At,← smul_sub]
  exact (A.van x).smul_mem _ h

def LocalMap (f : A →ₗ[ℝ] B) := ∀ x : X, ∀ u ∈ A.van x, f u ∈ B.van x

theorem LocalMap.at_eq {f : A →ₗ[ℝ] B} (hf : LocalMap f) {u v : A}
    (h : At x u v) : At x (f u) (f v) := by
  rw [At,← map_sub]
  exact hf x _ h

/-- A family of local sections defines the zero germ in the quotient
if near the given point the family comes from one section. -/
def Term.quot (A : Term X) : Term X where
  carrier := X → A
  van x :=
    { carrier := {u | ∃ v : A, ∀ᶠ y in 𝓝 x, At y (u y) v}
      zero_mem' := ⟨0,Eventually.of_forall fun _ => At.refl _ _⟩
      add_mem' := by
        rintro u w ⟨v,hv⟩ ⟨t,ht⟩
        exact ⟨v+t,(hv.and ht).mono fun _ h => h.1.add h.2⟩
      smul_mem' := by
        rintro c u ⟨v,hv⟩
        exact ⟨c • v,hv.mono fun _ h => h.smul c⟩ }
  near := by
    rintro x u ⟨v,hv⟩
    exact (eventually_eventually_nhds.mpr hv).mono fun _ h => ⟨v,h⟩

theorem van_quot (u : X → A) :
    u ∈ A.quot.van x ↔ ∃ v : A, ∀ᶠ y in 𝓝 x, At y (u y) v := Iff.rfl

def pointwise (f : A →ₗ[ℝ] B) : A.quot →ₗ[ℝ] B.quot where
  toFun := fun (u : X → A) y => f (u y)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_smul f _ _

theorem LocalMap.pointwise {f : A →ₗ[ℝ] B} (hf : LocalMap f) :
    LocalMap (pointwise f) := by
  rintro x u ⟨v,hv⟩
  exact ⟨f v,hv.mono fun _ h => hf.at_eq h⟩

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
