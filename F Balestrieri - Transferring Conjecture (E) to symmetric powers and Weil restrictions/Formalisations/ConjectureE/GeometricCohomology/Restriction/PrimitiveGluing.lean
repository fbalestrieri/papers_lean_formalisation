import ConjectureE.GeometricCohomology.Restriction.Coboundary

/-! # Gluing local primitives across an open cover by two sets -/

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

theorem cut_surjective (h : V ⊆ U) (K : Type) [CommRing K] (n : ℕ) :
    Function.Surjective (cut (incl h) K n) :=
  extend_singular (incl_emb h).injective K n

theorem glue_cochains (q : Cover S U V W) (x : SC (space U) K n)
    (y : SC (space V) K n) (h : cut (incl q.k) K n x = cut (incl q.j) K n y) :
    ∃ z : SC (space S) K n, cut (incl q.i) K n z = x ∧ cut (incl q.f) K n z = y := by
  obtain ⟨z,rfl⟩ := cut_surjective q.i K n x
  have he : cut (incl q.j) K n (y - cut (incl q.f) K n z) = 0 := by
    rw [map_sub,← h,← cut_comp,← cut_comp,q.comm,sub_self]
  obtain ⟨w,hw,hw'⟩ := q.square.extend he
  exact ⟨w + z,by rw [map_add,hw,zero_add],by rw [map_add,hw',sub_add_cancel]⟩

theorem transition_closed (q : Cover S U V W) (x : SC (space S) K (n+1))
    {u : SC (space U) K n} {v : SC (space V) K n}
    (hu : deriv u = cut (incl q.i) K _ x) (hv : deriv v = cut (incl q.f) K _ x) :
    deriv (cut (incl q.k) K n u - cut (incl q.j) K n v) = 0 := by
  have hd (x y : SC (space W) K n) : deriv (x-y) = deriv x - deriv y := map_sub _ _ _
  rw [hd,← cut_deriv,← cut_deriv,hu,hv,← cut_comp,← cut_comp,q.comm,sub_self]

/-- If the difference of two local primitives is exact on the overlap,
adjust one primitive there and glue. Subdivision removes the residual
error on simplices crossing the two opens. -/
theorem glue_primitives (q : Cover S U V W) {x : SC (space S) K (n+1)}
    (hx : deriv x = 0) {u : SC (space U) K n} {v : SC (space V) K n}
    (hu : deriv u = cut (incl q.i) K _ x) (hv : deriv v = cut (incl q.f) K _ x)
    (h : Coboundary (cut (incl q.k) K n u - cut (incl q.j) K n v)) :
    Coboundary x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,rfl⟩ := cut_surjective q.j K (n-1) y
  let t := Node.Cohomology.d (chains (space V)) K (n-1) n z
  have ht : cut (incl q.k) K n u = cut (incl q.j) K n (t + v) := by
    rw [map_add,show cut (incl q.j) K n t = _ from cut_d (incl q.j) z n,hy,sub_add_cancel]
  have hv' : deriv (t + v) = cut (incl q.f) K _ x := by
    rw [deriv,map_add,show Node.Cohomology.d _ _ n (n+1) t = 0 from
      Node.Cohomology.d_d z _ _,zero_add]
    exact hv
  obtain ⟨w,hw,hw'⟩ := glue_cochains q u (t + v) ht
  have hd : deriv (x - deriv w) = 0 := by
    rw [deriv,map_sub,show Node.Cohomology.d _ _ (n+1) (n+2) x = 0 from hx,
      show Node.Cohomology.d _ _ _ _ (deriv w) = 0 from Node.Cohomology.d_d w _ _,sub_zero]
  obtain ⟨a,_,_,ha⟩ := q.square.primitive hd
    (by rw [map_sub,cut_deriv,hw,hu,sub_self]) (by rw [map_sub,cut_deriv,hw',hv',sub_self])
  exact ⟨a+w,(map_add _ _ _).trans ((congrArg (· + deriv w) ha).trans (sub_add_cancel _ _))⟩

end
end ConjectureE.GeometricCohomology.Lefschetz
