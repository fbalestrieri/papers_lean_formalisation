import ConjectureE.GeometricCohomology.Restriction.WeakCriterion

/-! # Potentials for singular one-cocycles -/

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

open Support
variable {P Q R : Set X}

def Potential (x : SC X K 1) (u : X → K) : Prop := deriv (values u) = x

theorem cut_values (f : Y ⟶ X) (u : X → K) :
    cut f K 0 (values u) = values (u ∘ f) := by
  refine simplex_ext (P := Sing Y) ?_
  intro σ
  exact (cut_apply _ _ _).trans ((at_vertex _ _).trans (at_vertex (u ∘ f) σ).symm)

theorem represents (x : SC X K 0) : ∃ u : X → K, values u = x := by
  let u (z : X) := x (simplex (Sing X) (ULift.up (constant (Domain 0) z)))
  refine ⟨u,simplex_ext (P := Sing X) ?_⟩
  intro σ
  refine (at_vertex u σ).trans ?_
  have h : (ULift.up (constant (Domain 0) (morph σ default)) : (Sing X) _⦋0⦌) = σ :=
    sub_ext (fun t => congrArg (morph σ) (Subsingleton.elim _ _))
  unfold u
  exact congrArg (fun s => x (simplex (Sing X) s)) h

theorem potential {x : SC X K 1} (hx : deriv x = 0)
    (h : Subsingleton (Singular X K 1)) : ∃ u, Potential x u := by
  obtain ⟨y,hy⟩ := (cls_zero (C := chains X) (K := K) (n := 1) ⟨x,hx⟩).mp
    (Subsingleton.elim _ _)
  obtain ⟨u,hu⟩ := represents (X := X) (K := K) y
  exact ⟨u,by unfold Potential; rw [hu]; exact hy⟩

theorem Potential.pull {x : SC X K 1} {u : X → K} (h : Potential x u) (f : Y ⟶ X) :
    Potential (cut f K 1 x) (u ∘ f) := by
  unfold Potential
  rw [← cut_values,← cut_deriv,h]

theorem Potential.diff [PathConnectedSpace X] {x : SC X K 1} {u v : X → K}
    (hu : Potential x u) (hv : Potential x v) (p q : X) : u p - v p = u q - v q := by
  let c : cocycles (chains X) K 0 := ⟨values u - values v,show deriv _ = 0 by
    rw [deriv_sub,hu,hv,sub_self]⟩
  let a (z : X) : (Sing X) _⦋0⦌ := ULift.up (constant (Domain 0) z)
  have he (z : X) : c.val (simplex (Sing X) (a z)) = u z - v z :=
    congrArg₂ (· - ·) (at_vertex u (a z)) (at_vertex v (a z))
  exact (he p).symm.trans ((zero_constant c (a p) (a q)).trans (he q))

theorem Potential.shift {x : SC X K 1} {u : X → K} (h : Potential x u) (c : K) :
    Potential x (fun p => u p + c) := by
  let z : cocycles (chains X) K 0 := constZero (Sing X) c
  have he : values (fun p => u p + c) = values u + z.val := by
    refine simplex_ext (P := Sing X) ?_
    intro σ
    exact (at_vertex _ _).trans (congrArg₂ (· + ·) (at_vertex u σ).symm
      (assign_simplex (Sing X) (fun _ => c) σ).symm)
  unfold Potential
  rw [he,deriv,map_add,show Node.Cohomology.d _ _ _ _ z.val = 0 from z.property,add_zero]
  exact h

theorem Potential.prescribe {x : SC X K 1} {u : X → K} (h : Potential x u) (p : X) (k : K) :
    ∃ v, Potential x v ∧ v p = k :=
  ⟨_,h.shift (k-u p),add_sub_cancel _ _⟩

theorem potential_homotopy {x : SC X K 1} (hx : deriv x = 0) {i j : Y ⟶ X}
    (h : TopCat.Homotopy i j) {v : Y → K} (hv : Potential (cut i K 1 x) v) :
    ∃ u, Potential (cut j K 1 x) u := by
  let c : cocycles (chains X) K 1 := ⟨x,hx⟩
  have h₀ : restrict i K 1 (cls c) = 0 :=
    (cls_zero (cycleMap (Node.Cohomology.push i) (RingHom.id _) _ c)).mpr ⟨values v,hv⟩
  obtain ⟨y,hy⟩ := (cls_zero (cycleMap (Node.Cohomology.push j) (RingHom.id _) _ c)).mp
    ((restrict_homotopy h _).symm.trans h₀)
  obtain ⟨u,hu⟩ := represents (X := Y) (K := K) y
  exact ⟨u,by unfold Potential; rw [hu]; exact hy⟩

theorem one_zero_of_local (h : ∀ x : SC X K 1, deriv x = 0 →
    ∃ u : X → K, ∀ z : X, ∃ (Y : TopCat.{0}) (f : Y ⟶ X),
      Topology.IsOpenEmbedding f ∧ z ∈ Set.range f ∧ Potential (cut f K 1 x) (u ∘ f)) :
    Subsingleton (Singular X K 1) := by
  have he (v : Singular X K 1) : v = 0 := by
    obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective v
    obtain ⟨u,hu⟩ := h x.val x.property
    have hz : ZeroOn (x.val - deriv (values u)) Set.univ := by
      intro z _
      obtain ⟨Y,f,hf,hz,he⟩ := hu z
      refine zero_range hf ?_ z hz
      rw [map_sub,cut_deriv,cut_values,he,sub_self]
      exact ZeroOn.zero
    have hd : deriv (x.val - deriv (values u)) = 0 := by
      rw [deriv_sub,show deriv x.val = 0 from x.property,
        show deriv (deriv _) = 0 from Node.Cohomology.d_d (values u) _ _,sub_zero]
    obtain ⟨w,_,hw⟩ := germs_primitive hz hd
    exact (cls_zero x).mpr ⟨w + values u,(map_add _ _ _).trans
      ((congrArg (· + deriv (values u)) hw).trans (sub_add_cancel _ _))⟩
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
