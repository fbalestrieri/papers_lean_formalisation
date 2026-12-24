import ConjectureE.ComparisonTheory.CurveOpenPrimitive

/-! # Fibrewise detection in degrees one and two -/

open CategoryTheory TopologicalSpace Topology Filter
namespace ConjectureE.BrauerGeometry.Ordered.Topological
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.BundleLeray
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial
open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {s : B ⟶ X}
    {K : Type} [CommRing K] {n r : ℕ}

variable [StronglyLocallyContractibleSpace B]
    (hs : s ≫ f = 𝟙 B) (hf : LocalProduct f)
    (hc : ∀ b, PathConnectedSpace (fibre f b))
    (hz : ∀ b, Subsingleton (Singular (fibre f b) K 1))
include hs hf hc hz

/-- A class of degree two which restricts to zero on every fibre
comes from the section, provided the fibre characters vanish. -/
theorem descend_two (u : Singular X K 2)
    (hu : ∀ b, restrict (atFibre f b) K 2 u = 0) :
    u = restrict f K 2 (restrict s K 2 u) := by
  obtain ⟨A,h₀,hres⟩ := vertical hs hc K
  have hA : Vertical f s A := ⟨h₀,hres⟩
  obtain ⟨v,rfl⟩ := (boundaries (chains X) K 2).mkQ_surjective u
  let w := away f s K 2 v.val
  have hw : Vanishes (deriv w) (f ⁻¹' Set.univ) := by
    unfold w Vanishes
    rw [away_deriv,show deriv v.val = 0 from v.property,map_zero,map_zero]
  have H (b : B) (_ : b ∈ Set.univ) (z : cocycles (chains (fibre f b)) K 2)
      (e : z.val = cut (atFibre f b) K 2 w) : cls z = 0 := by
    let a := cycleMap (push (atFibre f b)) (RingHom.id _) 2 v
    obtain ⟨c,hc,he⟩ := away_fibre (n := 1) hs v.val b a rfl
    rw [show z = c from Subtype.ext (e.trans hc.symm),he]
    exact hu b
  obtain ⟨t,ht⟩ := tube_primitive hf hs hA hz isOpen_univ w (away_twice hs _) hw H
  have h : deriv t = w := by
    symm
    apply sub_eq_zero.mp
    apply simplex_ext (P := Sing X)
    intro σ
    exact (vanishes_iff _ _).mp ht σ (fun _ => Set.mem_univ _)
  rw [← restrict_comp]
  apply sub_eq_zero.mp
  let z := cycleMap (push (f ≫ s)) (RingHom.id K) 2 v
  change cls v - cls z = 0
  rw [cls,cls,← map_sub]
  exact (cls_zero _).mpr ⟨t,h⟩

theorem descend_low [PreconnectedSpace B] (b : B) (hr : 0 < r) (hr' : r ≤ 2)
    (u : Singular X K r) (hu : ∀ b, restrict (atFibre f b) K r u = 0) :
    u = restrict f K r (restrict s K r u) := by
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
  · have w : 𝟙 X ≫ f = f ≫ 𝟙 B := by simp
    obtain ⟨v,hv⟩ := descends w hs hf hf hc b (fun a => (hz b).elim _ _) hr hr'
      (by intro e; contradiction) u
    rw [restrict_id] at hv
    rw [hv,← restrict_comp s,hs,restrict_id]
  exact descend_two hs hf hc hz u hu

end
end ConjectureE.BrauerGeometry.Ordered.Topological
