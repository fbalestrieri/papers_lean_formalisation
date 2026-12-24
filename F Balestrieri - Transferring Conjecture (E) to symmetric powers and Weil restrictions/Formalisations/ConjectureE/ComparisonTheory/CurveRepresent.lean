import ConjectureE.ComparisonTheory.CurveDescent

/-! # Representing locally defined fibre classes by cochains on the total space -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {x : B} {r : B ⟶ X}

abbrev atFibre (f : X ⟶ B) (x : B) : fibre f x ⟶ X := sub (f ⁻¹' {x})

theorem away_twice (hr : r ≫ f = 𝟙 B) (v : SC X K n) :
    away f r K n (away f r K n v) = away f r K n v := by
  have H : (f ≫ r) ≫ f ≫ r = f ≫ r := by
    rw [← Category.assoc,Category.assoc f r f,hr,Category.comp_id]
  rw [away_apply,away_apply,map_sub,← cut_comp,H,sub_self,sub_zero]

theorem away_fibre (hr : r ≫ f = 𝟙 B) (v : SC X K (n+1)) (x : B)
    (b : cocycles (chains (fibre f x)) K (n+1))
    (hb : b.val = cut (atFibre f x) K (n+1) v) :
    ∃ c : cocycles (chains (fibre f x)) K (n+1),
      c.val = cut (atFibre f x) K (n+1) (away f r K (n+1) v) ∧ cls c = cls b := by
  let z : fibre f x := ⟨r x,congrArg (fun t : B ⟶ B => t x) hr⟩
  let j := constant (fibre f x) z
  haveI : Nonempty (fibre f x) := ⟨z⟩
  have H : j ≫ atFibre f x = atFibre f x ≫ f ≫ r := by
    apply TopCat.ext
    intro t
    exact congrArg r (show f t.val = x from t.property).symm
  refine ⟨b - cycleMap (push j) (RingHom.id _) _ b,?_,?_⟩
  · change b.val - cut j K _ b.val = _
    rw [hb,away_apply,map_sub,← cut_comp,← cut_comp,H]
  rw [cls,map_sub]
  exact sub_eq_self.mpr (constant_zero (fibre f x) z (cls b))

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
