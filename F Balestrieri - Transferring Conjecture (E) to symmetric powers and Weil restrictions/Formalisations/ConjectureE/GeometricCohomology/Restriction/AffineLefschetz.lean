import ConjectureE.GeometricCohomology.Restriction.UpperAffine

/-! # Weak Lefschetz for compact pairs with smooth affine complement -/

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

open Filter Topology Metric
variable {M V : Type} [NormedAddCommGroup V]
    [ProperSpace V] {G : X → V}

theorem exhaustion_norm (ha : IsOpen A) (hc : IsClosedEmbedding (A.restrict G)) :
    Exhaustion A (fun x => ‖G x‖ ^ 2) := by
  refine ⟨ha,((continuousOn_iff_continuous_restrict.mpr hc.continuous).norm.pow 2),
    fun _ _ => sq_nonneg _,?_⟩
  intro r
  by_cases hr : 0 ≤ r
  · have H := (hc.isCompact_preimage (isCompact_closedBall (0 : V) (Real.sqrt r))).image
      continuous_subtype_val
    have he : Subtype.val '' ((A.restrict G) ⁻¹' closedBall 0 (Real.sqrt r)) =
        lower A (fun x => ‖G x‖ ^ 2) r := by
      ext x
      constructor
      · rintro ⟨⟨x,hx⟩,h,rfl⟩
        refine ⟨hx,(Real.le_sqrt (norm_nonneg _) hr).mp ?_⟩
        rw [Set.mem_preimage,mem_closedBall,dist_zero_right] at h
        exact h
      rintro ⟨hx,h⟩
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      rw [Set.mem_preimage,mem_closedBall,dist_zero_right]
      exact Real.le_sqrt_of_sq_le h
    exact he ▸ H
  have he : lower A (fun x => ‖G x‖ ^ 2) r = ∅ :=
    Set.eq_empty_of_forall_notMem (fun x hx => hr ((sq_nonneg _).trans hx.2))
  rw [he]
  exact isCompact_empty

variable [InnerProductSpace ℂ V] [InnerProductSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The complement has a closed embedding in a complex Euclidean space which is a
holomorphic immersion in local coordinates of complex dimension at least three. -/
structure Affine (A : Set X) (G : X → V) : Prop where
  opened : IsOpen A
  closed : IsClosedEmbedding (A.restrict G)
  chart : ∀ x ∈ A, ∃ m : ℕ, 3 ≤ m ∧ ∃ e : OpenPartialHomeomorph (Fin m → ℂ) X,
    0 ∈ e.source ∧ e 0 = x ∧ ContDiffAt ℂ 2 (G ∘ e) 0 ∧
      Function.Injective (fderiv ℂ (G ∘ e) 0)

omit [ProperSpace V] in
theorem Affine.upper (h : Affine A G) (K : Type) [CommRing K] :
    UpperSlices A (fun x => ‖G x‖ ^ 2) K := by
  intro x hx
  obtain ⟨m,hm,e,he,hx',hc,hi⟩ := h.chart x hx
  have hd : 6 ≤ Module.finrank ℝ (Fin m → ℂ) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_pi,
      Fintype.card_fin]
    omega
  exact upper_affine (F := fun x => ‖G x‖ ^ 2) (K := K) h.opened hx e he hx' hd hc hi rfl

theorem Affine.lefschetz [CompactSpace X] [T2Space X]
    (l : LocallyContractibleSpace X) (p : LocallyContractibleSpace P)
    (h : Affine Pᶜ G) (K : Type) [CommRing K] :
    Function.Surjective (restrict (Support.sub P) K 0) ∧
    Function.Bijective (restrict (Support.sub P) K 1) ∧
    Function.Injective (restrict (Support.sub P) K 2) :=
  Weak.lefschetz l p (exhaustion_norm h.opened h.closed) (h.upper K)

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
