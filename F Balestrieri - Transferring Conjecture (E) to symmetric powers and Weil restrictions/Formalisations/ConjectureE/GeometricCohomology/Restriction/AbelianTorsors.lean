import ConjectureE.GeometricCohomology.Restriction.ChartPotentials

/-! # Triviality of abelian torsors from first homology -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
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

variable {G : Type} [AddCommGroup G]

theorem negligible_iff (x : SC X K n) :
    Negligible (setOf (@Chart X)) x ↔ ∀ U, Chart U → cut (sub U) K n x = 0 := by
  constructor
  · intro h U hU
    exact (vanishes_iff x U).mpr fun σ hσ => h σ ⟨U,hU,hσ⟩
  rintro h σ ⟨U,hU,hσ⟩
  exact (vanishes_iff x U).mp (h U hU) σ hσ

theorem Compatible.primitive (a : Atlas X) [Subsingleton (integral X 1)]
    {f : Set X → X → K} (h : Compatible f) :
    ∃ y : SC X K 0, ∀ U, Chart U → deriv (cut (sub U) K 0 (values (f U) - y)) = 0 := by
  obtain ⟨x,hx⟩ := h.small a
  have hd : Negligible (setOf (@Chart X)) (deriv x) := by
    apply (negligible_iff _).mpr
    intro U hu
    rw [cut_deriv,hx U hu,← cut_deriv,show deriv (deriv (values (f U))) = 0 from
      Node.Cohomology.d_d _ _ _,map_zero]
  obtain ⟨w,hw,he⟩ := hd.exact a.covers (Node.Cohomology.d_d _ _ _)
  let c : cocycles (chains X) K 1 := ⟨x-w,show deriv _ = 0 by rw [deriv_sub,he,sub_self]⟩
  haveI := singular_one X K
  obtain ⟨y,hy⟩ := (cls_zero c).mp (Subsingleton.elim _ _)
  change SC X K 0 at y
  change deriv y = x-w at hy
  refine ⟨y,fun U hU => ?_⟩
  rw [← cut_deriv,deriv_sub,hy,map_sub,map_sub,(negligible_iff _).mp hw U hU,
    sub_zero,hx U hU,sub_self]

theorem Compatible.ring (a : Atlas X) [Subsingleton (integral X 1)]
    {f : Set X → X → K} (h : Compatible f) :
    ∃ g : X → K, ∀ U, Chart U → ∃ t, ∀ x ∈ U, f U x = g x + t := by
  obtain ⟨y,hy⟩ := h.primitive a
  let g (x : X) := y (simplex (Sing X) (ULift.up (constant (Domain 0) x)))
  refine ⟨g,fun U hU => ?_⟩
  haveI := hU.path
  let z : cocycles (chains (space U)) K 0 := ⟨_,hy U hU⟩
  let v (x : U) : (Sing (space U)) _⦋0⦌ :=
    ULift.up (constant (Domain 0) (X := space U) x)
  obtain ⟨u,hu⟩ := hU.nonempty
  refine ⟨z.val (simplex (Sing (space U)) (v ⟨u,hu⟩)),fun x hx => ?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  let w := v ⟨x,hx⟩
  refine Eq.trans ?_ (zero_constant z w (v ⟨u,hu⟩))
  symm
  refine (cut_apply (sub U) (values (f U) - y) w).trans ?_
  exact congrArg (· - g x) (at_vertex (f U) (image (sub U) w))

/-- A family of local potentials differing by constants on nested
charts comes from a global function, up to independent chart constants.
The additive group need not be a field or even finite. -/
theorem Compatible.global (a : Atlas X) [Subsingleton (integral X 1)]
    {f : Set X → X → G} (h : Compatible f) :
    ∃ g : X → G, ∀ U, Chart U → ∃ t, ∀ x ∈ U, f U x = g x + t := by
  letI : Module ℤᵐᵒᵖ G := Module.compHom G
    ((RingHom.id ℤ).fromOpposite fun x y => Commute.all _ _)
  letI : IsCentralScalar ℤ G := ⟨fun _ _ => rfl⟩
  let i := (TrivSqZeroExt.inrHom ℤ G).toAddMonoidHom
  let p := TrivSqZeroExt.sndHom ℤ G
  obtain ⟨g,hg⟩ := Compatible.ring (K := TrivSqZeroExt ℤ G) a (h.map i)
  refine ⟨p ∘ g,fun U hU => ?_⟩
  obtain ⟨t,ht⟩ := hg U hU
  exact ⟨p t,fun x hx => (congrArg p (ht x hx)).trans (map_add p _ _)⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
