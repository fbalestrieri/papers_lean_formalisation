import ConjectureE.GeometricCohomology.Restriction.UniformControl
import ConjectureE.GeometricCohomology.Restriction.ShrinkOverlap

/-! # Finite coefficient control over compact subsets -/

namespace ConjectureE.GeometricCohomology.Lefschetz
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

variable [T2Space E]

theorem controlled_union_succ (hS : IsCompact S) (hT : IsCompact T)
    (hu : U ⊆ W) (hv : V ⊆ W) (hU : IsOpen U) (hV : IsOpen V) (hs : S ⊆ U) (ht : T ⊆ V)
    (x : SC (space W) K (n+1)) (hx : deriv x = 0)
    (ha : Coboundary (cut (incl hu) K _ x)) (hb : Coboundary (cut (incl hv) K _ x))
    (ih : ∀ y : SC (space (U ∩ V)) K n, deriv y = 0 → Controlled y (S ∩ T)) :
    Controlled x (S ∪ T) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  change deriv (n := n) a = _ at ha
  change deriv (n := n) b = _ at hb
  let q : Cover (U ∪ V) U V (U ∩ V) := ⟨hU,hV,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  let z := cut (incl (Set.union_subset hu hv)) K (n+1) x
  have haz : deriv a = cut (incl q.i) K _ z := by unfold z; rw [cut_twice]; exact ha
  have hbz : deriv b = cut (incl q.f) K _ z := by unfold z; rw [cut_twice]; exact hb
  obtain ⟨R,_,φ,hφ,D,hD,hd,i,he⟩ := ih _ (transition_closed q z haz hbz)
  obtain ⟨A,B,hA,hB,hsa,htb,j,k,l⟩ := shrink_overlap hS hT hU hV hs ht hD hd
  let p : Cover (A ∪ B) A B (A ∩ B) := ⟨hA,hB,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  let m := Set.union_subset (j.trans hu) (k.trans hv)
  refine ⟨R,inferInstance,φ,hφ,A ∪ B,hA.union hB,Set.union_subset_union hsa htb,m,?_⟩
  refine glue_primitives p (cut_closed _ (post_closed φ hx))
    (u := cut (incl j) R n (post φ a)) (v := cut (incl k) R n (post φ b)) ?_ ?_ ?_
  · rw [← cut_deriv,← post_deriv,ha,post_cut,cut_twice,cut_twice]
  · rw [← cut_deriv,← post_deriv,hb,post_cut,cut_twice,cut_twice]
  have e := he.cut_of_subset l
  rw [post_sub,post_cut,post_cut,map_sub,cut_twice,cut_twice] at e
  rw [cut_twice,cut_twice]
  exact e

/-- A cocycle on an open neighborhood of a compact set in a locally
contractible space can be killed near the compact set by dividing its
coefficients by a finitely generated subgroup, followed by an embedding. -/
theorem controlled_compact [LocallyCompactSpace E] (lc : LocallyContractibleSpace E)
    (hW : IsOpen W) (x : SC (space W) K n) (hx : deriv x = 0)
    (hS : IsCompact S) (hs : S ⊆ W) : Controlled x S := by
  induction n generalizing K S W with
  | zero =>
    suffices h : UniformControl x S from h (LinearMap.id : K →ₗ[ℤ] K)
    refine compact_pieces hS ?_ ?_ ?_
      (fun z hz => uniformControl_near lc hW x hx z (hs hz))
    · intro R _ φ
      exact UniformControl.empty x φ
    · intro P Q h t R _ φ
      exact (t φ).mono h
    intro A B _ _ ha hb L _ φ
    exact UniformControl.union hx ha hb (fun hu hv hU hV hA hB y _ =>
      controlled_union_zero hu hv hU hV hA hB y) φ
  | succ n ih =>
    suffices h : UniformControl x S from h (LinearMap.id : K →ₗ[ℤ] K)
    refine compact_pieces hS ?_ ?_ ?_
      (fun z hz => uniformControl_near lc hW x hx z (hs hz))
    · intro R _ φ
      exact UniformControl.empty x φ
    · intro P Q h t R _ φ
      exact (t φ).mono h
    intro A B ha hb pa pb L _ φ
    refine UniformControl.union hx pa pb ?_ φ
    intro R _ U V hu hv hU hV hA hB y hy a b
    exact controlled_union_succ ha hb hu hv hU hV hA hB y hy a b fun w hw =>
      ih (hU.inter hV) w hw (ha.inter_right hb.isClosed) (Set.inter_subset_inter hA hB)

end
end ConjectureE.GeometricCohomology.Lefschetz
