import ConjectureE.GeometricCohomology.Restriction.Partitions

/-! # Connecting two relative primitives -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

open Support
variable {P Q R : Set X}

def ExactOn (x : SC X K n) (A P : Set X) : Prop :=
  ∃ y : SC X K (n-1), RelativeOn y A P ∧
    ZeroOn (x - Node.Cohomology.d (chains X) K (n-1) n y) A

theorem ExactOn.mono {x : SC X K n} (h : ExactOn x A P) (i : B ⊆ A) : ExactOn x B P := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hy.mono i,he.mono i⟩

theorem ExactOn.of_zero {x : SC X K n} (h : ZeroOn x A) : ExactOn x A P :=
  ⟨0,RelativeOn.zero,by rw [map_zero,sub_zero]; exact h⟩

theorem ExactOn.zero {x : SC X K 0} (h : ExactOn x A P) : ZeroOn x A := by
  obtain ⟨y,_,he⟩ := h
  have hz : Node.Cohomology.d (chains X) K 0 0 y = 0 :=
    (show Coboundary (X := X) (n := 0) _ from ⟨y,rfl⟩).zero_degree
  change ZeroOn (x - Node.Cohomology.d (chains X) K 0 0 y) A at he
  rwa [hz,sub_zero] at he

theorem ExactOn.succ {x : SC X K (n+1)} :
    ExactOn x A P ↔ ∃ y : SC X K n, RelativeOn y A P ∧ ZeroOn (x - deriv y) A := Iff.rfl

theorem RelativeOn.of_support {x : SC X K n} (h : RelativeOn x A P) (i : supp x ⊆ A) :
    RelativeOn x B P := by
  intro z hz
  by_cases e : z.val ∈ A
  · exact h z e
  have he : ZeroOn x Aᶜ := fun _ hz hs => hz (i hs)
  exact he.relative P z e

theorem RelativeOn.replace {x y : SC X K n} (h : RelativeOn x A P)
    (e : ZeroOn (x-y) A) : RelativeOn y A P := by
  simpa only [sub_sub_cancel] using h.sub (e.relative P)

theorem ZeroOn.deriv_replace {x : SC X K (n+1)} {y z : SC X K n}
    (h : ZeroOn (x-Node.Subdivision.deriv y) A) (e : ZeroOn (y-z) A) : ZeroOn (x-Node.Subdivision.deriv z) A := by
  have t := h.add e.deriv
  rw [deriv_sub,sub_add_sub_cancel] at t
  exact t

theorem transition {x : SC X K (n+1)} {y z : SC X K n}
    (hy : ZeroOn (x - deriv y) A) (hz : ZeroOn (x - deriv z) B) :
    ZeroOn (deriv (y-z)) (A ∩ B) := by
  have t := (hz.mono (Set.inter_subset_right (s := A))).sub (hy.mono Set.inter_subset_left)
  rw [sub_sub_sub_cancel_left] at t
  rwa [deriv_sub]

theorem merge_exact [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    {x : SC X K (n+1)} {y z : SC X K n}
    (hy : RelativeOn y A P) (ey : ZeroOn (x-deriv y) A)
    (hz : RelativeOn z B P) (ez : ZeroOn (x-deriv z) B)
    (e : ZeroOn (y-z) (A ∩ B)) : ExactOn x (A ∪ B) P := by
  obtain ⟨u,v,huv,_,_,hu,hv⟩ := split_away hA hB e
  let w := y-u
  have ha : ZeroOn (y-w) A := by unfold w; rwa [sub_sub_cancel]
  have hw : w = v+z := by
    unfold w
    rw [sub_eq_iff_eq_add,add_right_comm,add_comm v u,huv,sub_add_cancel]
  have hb : ZeroOn (z-w) B := by
    have h : ZeroOn (w-z) B := by rwa [hw,add_sub_cancel_right]
    simpa only [zero_sub,neg_sub] using (ZeroOn.zero.sub h)
  exact ExactOn.succ.mpr ⟨w,(hy.replace ha).union (hz.replace hb),
    (ey.deriv_replace ha).union (ez.deriv_replace hb)⟩

theorem correct [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hD : IsOpen D) (i : A ∩ B ⊆ D) {x : SC X K (n+1)} {y z : SC X K n}
    (hy : RelativeOn y A P) (ey : ZeroOn (x-deriv y) A)
    (hz : RelativeOn z B P) (ez : ZeroOn (x-deriv z) B)
    (e : ExactOn (y-z) D P) : ExactOn x (A ∪ B) P := by
  obtain ⟨t,ht,he⟩ := e
  obtain ⟨s,hs,hD',h'⟩ := trim (hA.inter hB) hD i t
  let u := Node.Cohomology.d (chains X) K (n-1) n s
  have hu : RelativeOn u A P := ((hs.relative ht).of_support hD').d _
  refine merge_exact hA hB (hy.sub hu) ?_ hz ez ?_
  · rw [deriv_sub,show deriv u = 0 from Node.Cohomology.d_d _ _ _,sub_zero]
    exact ey
  have v := (he.mono i).add (h'.d n)
  rw [map_sub,sub_add_sub_cancel,sub_right_comm] at v
  exact v

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
