import ConjectureE.GeometricCohomology.Restriction.LocalControl

/-! # Successive coefficient changes for two compact sets -/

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

theorem cut_twice (i : U ⊆ V) (j : V ⊆ W) (x : SC (space W) K n) :
    cut (incl i) K n (cut (incl j) K n x) = cut (incl (i.trans j)) K n x := by
  rw [← cut_comp]
  rfl

theorem post_sub (φ : K →ₗ[ℤ] L) (x y : SC X K n) :
    post φ (x-y) = post φ x - post φ y := by
  exact LinearMap.ext fun _ => map_sub φ _ _

theorem UniformControl.union {x : SC (space W) K n} (hx : deriv x = 0)
    (hs : UniformControl x S) (ht : UniformControl x T)
    (glue : ∀ {R : Type} [CommRing R] {U V} (hu : U ⊆ W) (hv : V ⊆ W),
      IsOpen U → IsOpen V → S ⊆ U → T ⊆ V →
      ∀ y : SC (space W) R n, deriv y = 0 →
      Coboundary (cut (incl hu) R n y) → Coboundary (cut (incl hv) R n y) →
      Controlled y (S ∪ T)) : UniformControl x (S ∪ T) := by
  intro L _ φ
  obtain ⟨P,_,f,hf,U,hU,hS,hu,ha⟩ := hs φ
  obtain ⟨R,_,g,hg,V,hV,hT,hv,hb⟩ := ht (f.comp φ)
  apply Controlled.of_post hf
  apply Controlled.of_post hg
  exact glue hu hv hU hV hS hT _ (post_closed g (post_closed f (post_closed φ hx)))
    (ha.post g) hb

theorem glue_zero (q : Cover S U V W) (x : SC (space S) K 0)
    (hu : Coboundary (cut (incl q.i) K 0 x)) (hv : Coboundary (cut (incl q.f) K 0 x)) :
    Coboundary x := by
  have he := (q.square.negligible_iff x).mpr ⟨hu.zero_degree,hv.zero_degree⟩
  have hz : x = 0 := by
    refine simplex_ext (P := Sing (space S)) ?_
    intro σ
    obtain ⟨A,hA,hσ⟩ := q.square.covers.2 (morph σ default)
    exact he σ ⟨A,hA,fun t => (Subsingleton.elim (default : Domain 0) (ULift.up t)) ▸ hσ⟩
  rw [hz]
  exact Coboundary.zero

theorem controlled_union_zero (hu : U ⊆ W) (hv : V ⊆ W) (hU : IsOpen U)
    (hV : IsOpen V) (hs : S ⊆ U) (ht : T ⊆ V)
    (x : SC (space W) K 0) (ha : Coboundary (cut (incl hu) K 0 x))
    (hb : Coboundary (cut (incl hv) K 0 x)) : Controlled x (S ∪ T) := by
  let q : Cover (U ∪ V) U V (U ∩ V) := ⟨hU,hV,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  let i := Set.union_subset hu hv
  refine ⟨K,inferInstance,LinearMap.id,by rw [LinearMap.ker_id]; exact Submodule.fg_bot,
    U ∪ V,hU.union hV,Set.union_subset_union hs ht,i,glue_zero q _ ?_ ?_⟩
  · rw [cut_twice]
    exact ha
  rw [cut_twice]
  exact hb

end
end ConjectureE.GeometricCohomology.Lefschetz
