import ConjectureE.GeometricCohomology.Restriction.BanachSpace

/-! # Holomorphic line bundles and their finite compact covers -/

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

/-- A line bundle given by holomorphic transition functions on an open cover.
The coefficients convert fibre coordinates from the second frame to the first. -/
structure Line (A : Arcs M) (ι : Type) where
  U : ι → Set M
  opened : ∀ i, IsOpen (U i)
  covered : ∀ x, ∃ i, x ∈ U i
  g : ι → ι → M → ℂ
  hol : ∀ i j, Hol A (g i j) (U i ∩ U j)
  self : ∀ i x, x ∈ U i → g i i x = 1
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    g i j x * g j k x = g i k x

theorem Line.nonzero (L : Line A ι) {i j : ι} (hi : x ∈ L.U i) (hj : x ∈ L.U j) :
    L.g i j x ≠ 0 := by
  intro h
  have he := L.cocycle i j i x hi hj hi
  rw [h,zero_mul,L.self i x hi] at he
  exact zero_ne_one he

/-- A compact refinement whose interiors still cover the space. -/
structure Blocks (L : Line A ι) (v : J → ι) where
  K : J → Set M
  compact : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ L.U (v i)
  covered : ∀ x, ∃ i, x ∈ interior (K i)

variable {L : Line A ι} {v : J → ι}

theorem Line.blocks [CompactSpace M] (L : Line A ι) (h : Modelled A n) :
    ∃ (J : Type) (_ : Fintype J) (v : J → ι) (P Q : Blocks L v),
      (∀ i, CousinDomain A (P.K i)) ∧ ∀ i, Q.K i ⊆ interior (P.K i) := by
  choose v hv using L.covered
  choose K hn hi hk hd using fun x => h.small x ((L.opened _).mem_nhds (hv x))
  choose D hm hj hc _ using fun x => h.small x (interior_mem_nhds.mpr (hn x))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (D x)) (fun _ => isOpen_interior) (fun x _ =>
      Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hm x)⟩)
  have he (x : M) : ∃ i : s, x ∈ interior (D i.val) := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  have hf i := (hj i).trans interior_subset
  refine ⟨s,inferInstance,fun i => v i.val,
    ⟨fun i => K i.val,fun i => hk _,fun i => hi _,?_⟩,
    ⟨fun i => D i.val,fun i => hc _,fun i => (hf _).trans (hi _),he⟩,
    fun i => hd _,fun i => hj _⟩
  intro x
  obtain ⟨i,hx⟩ := he x
  exact ⟨i,interior_mono (hf _) hx⟩

namespace Blocks

variable (P : Blocks L v)

instance frameCompact (i : J) : CompactSpace (P.K i) :=
  isCompact_iff_compactSpace.mp (P.compact i)

instance overlapCompact [T2Space M] (i j : J) : CompactSpace (P.K i ∩ P.K j : Set M) :=
  isCompact_iff_compactSpace.mp ((P.compact i).inter (P.compact j))

theorem inside_open (i : J) : interior (P.K i) ⊆ L.U (v i) :=
  interior_subset.trans (P.inside i)

theorem overlap (i j : J) : P.K i ∩ P.K j ⊆ L.U (v i) ∩ L.U (v j) :=
  Set.inter_subset_inter (P.inside i) (P.inside j)

theorem hol (i j : J) : Hol A (L.g (v i) (v j)) (P.K i ∩ P.K j) :=
  (L.hol _ _).mono (P.overlap i j)

abbrev Cozero := ∀ i, space A (P.K i)
abbrev Coone := ∀ i j, space A (P.K i ∩ P.K j)
open space

def cycles : Submodule ℂ P.Coone where
  carrier := {c | ∀ i j k x, x ∈ P.K i → x ∈ P.K j → x ∈ P.K k →
    ev (c i j) x + L.g (v i) (v j) x * ev (c j k) x = ev (c i k) x}
  add_mem' {c d} hc hd := by
    intro i j k x hi hj hk
    simp only [Pi.add_apply]
    rw [space.add _ _ (show x ∈ P.K i ∩ P.K j from ⟨hi,hj⟩),
      space.add _ _ (show x ∈ P.K j ∩ P.K k from ⟨hj,hk⟩),
      space.add _ _ (show x ∈ P.K i ∩ P.K k from ⟨hi,hk⟩),← hc i j k x hi hj hk,← hd i j k x hi hj hk]
    ring
  smul_mem' a c hc := by
    intro i j k x hi hj hk
    simp only [Pi.smul_apply]
    rw [space.smul _ _ (show x ∈ P.K i ∩ P.K j from ⟨hi,hj⟩),
      space.smul _ _ (show x ∈ P.K j ∩ P.K k from ⟨hj,hk⟩),
      space.smul _ _ (show x ∈ P.K i ∩ P.K k from ⟨hi,hk⟩),← hc i j k x hi hj hk]
    ring
  zero_mem' := by
    intro i j k x hi hj hk
    simp only [Pi.zero_apply]
    rw [space.zero (A := A) (show x ∈ P.K i ∩ P.K j from ⟨hi,hj⟩),
      space.zero (A := A) (show x ∈ P.K j ∩ P.K k from ⟨hj,hk⟩),
      space.zero (A := A) (show x ∈ P.K i ∩ P.K k from ⟨hi,hk⟩),mul_zero,add_zero]

theorem closed [T2Space M] : IsClosed (P.cycles : Set P.Coone) := by
  change IsClosed {c : P.Coone | ∀ i j k x, x ∈ P.K i → x ∈ P.K j → x ∈ P.K k →
    ev (c i j) x + L.g (v i) (v j) x * ev (c j k) x = ev (c i k) x}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun x => isClosed_iInter fun hi => isClosed_iInter fun hj =>
    isClosed_iInter fun hk => isClosed_eq ?_ ?_
  have h (a b) (ha : x ∈ P.K a) (hb : x ∈ P.K b) :
      Continuous (fun c : P.Coone => ev (c a b) x) :=
    (space.continuous_ev A (show x ∈ P.K a ∩ P.K b from ⟨ha,hb⟩)).comp
      ((continuous_apply b).comp (continuous_apply a))
  · exact (h i j hi hj).add (continuous_const.mul (h j k hj hk))
  · exact (space.continuous_ev A (show x ∈ P.K i ∩ P.K k from ⟨hi,hk⟩)).comp
      ((continuous_apply k).comp (continuous_apply i))

instance cyclesComplete [T2Space M] [Fintype J] : CompleteSpace P.cycles :=
  @IsClosed.completeSpace_coe _ _ _ _ P.closed

end Blocks

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
