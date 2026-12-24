import ConjectureE.GeometricCohomology.Restriction.AnalyticCoboundary

/-! # Compact restriction of analytic Čech cocycles -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

variable {A : Arcs M} {B : Arcs N} {ι κ J : Type}

namespace Blocks

open space
variable {L : Line A ι} {v : J → ι} {P Q : Blocks L v}

def trimCycles (h : ∀ i, Q.K i ⊆ interior (P.K i)) (z : P.cycles) : Q.cycles :=
  Q.ofFunctions (entry z)
    (fun i j => (cont _).mono (Set.inter_subset_inter
      ((h i).trans interior_subset) ((h j).trans interior_subset)))
    (fun i j => (space.hol _).mono (interior_mono
      (Set.inter_subset_inter ((h i).trans interior_subset) ((h j).trans interior_subset))))
    (fun i j k _ hi hj hk => identity z i j k
      (interior_subset (h i hi)) (interior_subset (h j hj)) (interior_subset (h k hk)))

theorem trim_entry (h : ∀ i, Q.K i ⊆ interior (P.K i)) (z : P.cycles)
    {i j : J} (hi : x ∈ Q.K i) (hj : x ∈ Q.K j) :
    entry (trimCycles (Q := Q) h z) i j x = entry z i j x :=
  ofFunctions_entry hi hj

def trimLinear (h : ∀ i, Q.K i ⊆ interior (P.K i)) : P.cycles →ₗ[ℂ] Q.cycles where
  toFun := trimCycles h
  map_add' s t := by
    refine cycles_ext fun i j x hi hj => ?_
    rw [entry_add _ _ hi hj,trim_entry _ _ hi hj,trim_entry _ _ hi hj,trim_entry _ _ hi hj,
      entry_add _ _ (interior_subset (h i hi)) (interior_subset (h j hj))]
  map_smul' a s := by
    refine cycles_ext fun i j x hi hj => ?_
    rw [RingHom.id_apply,entry_smul _ _ hi hj,trim_entry _ _ hi hj,trim_entry _ _ hi hj,
      entry_smul _ _ (interior_subset (h i hi)) (interior_subset (h j hj))]

variable [T2Space M] [Fintype J]

def trim (h : ∀ i, Q.K i ⊆ interior (P.K i)) : P.cycles →L[ℂ] Q.cycles :=
  LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := P.cycles) (F := Q.cycles)
    (σ := RingHom.id ℂ) (trimLinear h) 1 fun z => by
      rw [one_mul]
      refine cycles_bound _ (norm_nonneg z) fun i j x hi hj => ?_
      change ‖entry (trimCycles (Q := Q) h z) i j x‖ ≤ _
      rw [trim_entry _ _ hi hj]
      exact coone_bound z.val (interior_subset (h i hi)) (interior_subset (h j hj))

theorem trim_apply (h : ∀ i, Q.K i ⊆ interior (P.K i)) (z : P.cycles)
    {i j : J} (hi : x ∈ Q.K i) (hj : x ∈ Q.K j) :
    entry (trim (Q := Q) h z) i j x = entry z i j x :=
  trim_entry h z hi hj

theorem trim_compact (a : Modelled A n) (h : ∀ i, Q.K i ⊆ interior (P.K i)) (r : ℝ) :
    IsCompact (closure (trim (P := P) (Q := Q) h '' closedBall 0 r)) := by
  let S := trim (P := P) (Q := Q) h '' closedBall 0 r
  let T (i j : J) := (fun z : Q.cycles => z.val i j) '' S
  have hc (i j : J) : IsCompact (closure (T i j)) := by
    have hs : Q.K i ∩ Q.K j ⊆ interior (P.K i ∩ P.K j) := by
      rw [interior_inter]
      exact Set.inter_subset_inter (h _) (h _)
    apply space.compact a hs (r := r)
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right z] at hz
    refine ⟨_,space.hol (z.val i j),?_,fun x hx => trim_apply h z hx.1 hx.2⟩
    intro x hx
    exact (coone_bound z.val (interior_subset hx).1 (interior_subset hx).2).trans hz
  have he : IsClosedEmbedding (Subtype.val : Q.cycles → Q.Coone) :=
    IsClosedEmbedding.subtypeVal Q.closed
  change IsCompact (closure S)
  rw [he.isEmbedding.isCompact_iff]
  refine IsCompact.of_isClosed_subset (s := {c : Q.Coone | ∀ i j, c i j ∈ closure (T i j)})
    (isCompact_pi_infinite fun i => isCompact_pi_infinite (hc i))
    (he.isClosedMap _ isClosed_closure) ?_
  rintro _ ⟨z,hz,rfl⟩ i j
  have ho : Continuous (fun z : Q.cycles => z.val i j) :=
    (continuous_apply j).comp (show Continuous (fun z : Q.cycles => z.val i) from
      (continuous_apply i).comp continuous_subtype_val)
  exact image_closure_subset_closure_image ho ⟨z,hz,rfl⟩

end Blocks

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
