import ConjectureE.ComparisonTheory.CurveTwo

/-! # Low-degree Leray descent for morphisms of fibrations -/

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

theorem descends_of_primitive (g : Y ⟶ X) (q : Y ⟶ C) (s : C ⟶ Y)
    (H : ∀ u : SC X K (n+1), deriv u = 0 →
      ∃ v, deriv v = away q s K (n+1) (cut g K (n+1) u))
    (u : Singular X K (n+1)) :
    ∃ t : Singular C K (n+1), restrict g K (n+1) u = restrict q K (n+1) t := by
  let z := restrict g K (n+1) u
  refine ⟨restrict s K (n+1) z,?_⟩
  rw [← restrict_comp]
  apply sub_eq_zero.mp
  obtain ⟨c,rfl⟩ := (boundaries (chains X) K (n+1)).mkQ_surjective u
  let b := cycleMap (push g) (RingHom.id K) (n+1) c
  let a := cycleMap (push (q ≫ s)) (RingHom.id K) (n+1) b
  change cls b - cls a = 0
  rw [cls,cls,← map_sub]
  obtain ⟨v,hv⟩ := H c.val c.property
  exact (cls_zero _).mpr ⟨v,hv⟩

/-- A morphism annihilating the first cohomology on one fibre
pulls every class in degree one back from the new base. The same
holds in degree two when the original fibres have no second cohomology. -/
theorem descends [StronglyLocallyContractibleSpace B] [StronglyLocallyContractibleSpace C]
    [PreconnectedSpace C] (w : g ≫ f = q ≫ h) (hs : s ≫ q = 𝟙 C)
    (hf : LocalProduct f) (hq : LocalProduct q)
    (hc : ∀ y, PathConnectedSpace (fibre q y))
    (y : C) (h₁ : ∀ a : Singular (fibre f (h y)) K 1,
      restrict (onFibre w y) K 1 a = 0)
    (hk : 0 < k) (hk' : k ≤ 2)
    (h₂ : k = 2 → ∀ x, Subsingleton (Singular (fibre f x) K 2))
    (u : Singular X K k) :
    ∃ t : Singular C K k, restrict g K k u = restrict q K k t := by
  obtain ⟨A,h₀,hres⟩ := vertical hs hc K
  have hA : Vertical q s A := ⟨h₀,hres⟩
  have hz := all_points w hf hq y h₁
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact descends_of_primitive (n := 0) g q s (one_primitive w hs hq hA hz) u
  · exact descends_of_primitive (n := 1) g q s
      (two_primitive w hs hq hA hz hf (h₂ rfl)) u

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
