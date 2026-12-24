import ConjectureE.GeometricCohomology.Restriction.CompactTrim

/-! # Lifting on a pair of finite compact covers -/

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

theorem patch (Q : Blocks L v) (K : Set M) (f : J → M → ℂ)
    (hc : ∀ i, ContinuousOn (f i) (K ∩ interior (Q.K i)))
    (hh : ∀ i, Hol A (f i) (interior K ∩ interior (Q.K i)))
    (he : ∀ i j x, x ∈ K → x ∈ interior (Q.K i) → x ∈ interior (Q.K j) → f i x = f j x) :
    ∃ b : space A K, ∀ i x, x ∈ K → x ∈ interior (Q.K i) → ev b x = f i x := by
  choose i hi using Q.covered
  let g x := f (i x) x
  have E j x (hx : x ∈ K) (hj : x ∈ interior (Q.K j)) : g x = f j x :=
    he _ _ _ hx (hi _) hj
  have h₁ : ContinuousOn g K := by
    intro x hx
    have hu := mem_nhdsWithin_of_mem_nhds (s := interior (Q.K (i x))) (t := K)
      (isOpen_interior.mem_nhds (hi x))
    exact ((hc _ x ⟨hx,hi _⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hu)).congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin,hu] with y hy hy'; exact E _ y hy hy') rfl
  have h₂ : Hol A g (interior K) := by
    intro x hx
    apply (hh (i x) x ⟨hx,hi _⟩).congr
    filter_upwards [isOpen_interior.mem_nhds hx,isOpen_interior.mem_nhds (hi x)] with y hy hy'
    exact (E _ y (interior_subset hy) hy').symm
  exact ⟨space.lift _ h₁ h₂,fun i x hx hi => (space.lift_apply (h := h₁) (k := h₂) hx).trans
    (E _ x hx hi)⟩

structure Splits (P : Blocks L v) (z : Q.cycles) (d : J → J → M → ℂ) : Prop where
  hol : ∀ i j, Hol A (d i j) (P.K i ∩ interior (Q.K j))
  diff : ∀ i a b x, x ∈ P.K i → x ∈ interior (Q.K a) → x ∈ interior (Q.K b) →
    L.g (v i) (v a) x * entry z a b x = d i a x - d i b x

theorem splits (z : Q.cycles) (h : ∀ i, CousinDomain A (P.K i)) :
    ∃ d, Splits P z d := by
  let U i a := L.U (v i) ∩ interior (Q.K a)
  let c i a b := L.g (v i) (v a) * entry z a b
  have H (i : J) : Cousin.Solvable A (U i) (c i) (P.K i) := by
    refine h i _ _ (fun a => (L.opened _).inter isOpen_interior) ?_ ?_ ?_
    · intro a b x hx
      refine (L.hol _ _ x ⟨hx.1.1,Q.inside_open _ hx.1.2⟩).mul ?_
      apply space.hol (z.val a b)
      rw [interior_inter]
      exact ⟨hx.1.2,hx.2.2⟩
    · intro a b d x ha hb hd
      simp only [c,Pi.mul_apply]
      rw [← identity z a b d (interior_subset ha.2) (interior_subset hb.2)
        (interior_subset hd.2),mul_add,← mul_assoc,
        L.cocycle _ _ _ _ ha.1 (Q.inside_open _ ha.2) (Q.inside_open _ hb.2)]
    intro x hx
    obtain ⟨a,ha⟩ := Q.covered x
    exact Set.mem_iUnion.mpr ⟨a,P.inside i hx,ha⟩
  choose D d hi hd using H
  exact ⟨d,fun i j x hx => (hd i).hol j x ⟨hi _ hx.1,P.inside i hx.1,hx.2⟩,
    fun i a b x hx ha hb => (hd i).value _ _ x (hi _ hx) ⟨P.inside i hx,ha⟩ ⟨P.inside i hx,hb⟩⟩

variable {d : J → J → M → ℂ} {z : Q.cycles}

theorem Splits.larger (hd : Splits P z d) :
    ∃ w : P.cycles, ∀ i j a x, x ∈ P.K i → x ∈ P.K j → x ∈ interior (Q.K a) →
      entry w i j x = L.g (v i) (v j) x * d j a x - d i a x := by
  let f i j a x := L.g (v i) (v j) x * d j a x - d i a x
  have H i j : ∃ w : space A (P.K i ∩ P.K j),
      ∀ a x, x ∈ P.K i ∩ P.K j → x ∈ interior (Q.K a) → ev w x = f i j a x := by
    have hh (a) : Hol A (f i j a) ((P.K i ∩ P.K j) ∩ interior (Q.K a)) :=
      fun x hx => ((P.hol _ _ x hx.1).mul (hd.hol j a x ⟨hx.1.2,hx.2⟩)).sub
        (hd.hol i a x ⟨hx.1.1,hx.2⟩)
    refine Q.patch _ _ (fun a => (hh a).continuousOn)
      (fun a => (hh a).mono (Set.inter_subset_inter_left _ interior_subset)) ?_
    intro a b x hx ha hb
    have he := L.cocycle _ _ _ x (P.inside i hx.1) (P.inside j hx.2) (Q.inside_open a ha)
    dsimp [f]
    linear_combination hd.diff i a b x hx.1 ha hb -
      L.g (v i) (v j) x * hd.diff j a b x hx.2 ha hb + entry z a b x * he
  choose w hw using H
  refine ⟨⟨w,?_⟩,fun i j a x hi hj ha => hw i j a x ⟨hi,hj⟩ ha⟩
  intro i j k x hi hj hk
  obtain ⟨a,ha⟩ := Q.covered x
  rw [hw _ _ a _ ⟨hi,hj⟩ ha,hw _ _ a _ ⟨hj,hk⟩ ha,hw _ _ a _ ⟨hi,hk⟩ ha]
  dsimp [f]
  rw [mul_sub,← mul_assoc,L.cocycle _ _ _ x (P.inside i hi) (P.inside j hj) (P.inside k hk)]
  ring

theorem Splits.smaller (hd : Splits P z d) (h : ∀ i, Q.K i ⊆ interior (P.K i)) :
    ∃ s : Q.Cozero, ∀ i a x, x ∈ Q.K i → x ∈ interior (Q.K a) →
      ev (s i) x = d i a x + entry z i a x := by
  have H (i : J) : ∃ s : space A (Q.K i), ∀ a x, x ∈ Q.K i → x ∈ interior (Q.K a) →
      ev s x = d i a x + entry z i a x := by
    refine Q.patch _ (fun a x => d i a x + entry z i a x) ?_ ?_ ?_
    · intro a
      exact ((hd.hol i a).continuousOn.mono
        (Set.inter_subset_inter ((h i).trans interior_subset) Set.Subset.rfl)).add
        ((cont (z.val i a)).mono (Set.inter_subset_inter Set.Subset.rfl interior_subset))
    · intro a x hx
      refine (hd.hol i a x ⟨interior_subset (h i (interior_subset hx.1)),hx.2⟩).add ?_
      apply space.hol (z.val i a)
      rw [interior_inter]
      exact hx
    · intro a b x hx ha hb
      linear_combination identity z i a b hx (interior_subset ha) (interior_subset hb) -
        hd.diff i a b x (interior_subset (h i hx)) ha hb
  choose s hs using H
  exact ⟨s,hs⟩

variable [T2Space M] [Fintype J]

theorem lift_cycles (hp : ∀ i, CousinDomain A (P.K i)) (h : ∀ i, Q.K i ⊆ interior (P.K i)) :
    ∀ z, ∃ s w, Q.delta s + trim (P := P) (Q := Q) h w = z := by
  intro z
  obtain ⟨d,hd⟩ := splits z hp
  obtain ⟨w,hw⟩ := hd.larger
  obtain ⟨s,hs⟩ := hd.smaller h
  refine ⟨s,w,cycles_ext fun i j x hi hj => ?_⟩
  obtain ⟨b,hb⟩ := Q.covered x
  rw [entry_add _ _ hi hj,delta_entry _ hi hj,trim_apply _ _ hi hj,hs _ b _ hi hb,hs _ b _ hj hb,
    hw _ _ b _ (interior_subset (h i hi)) (interior_subset (h j hj)) hb]
  linear_combination -(identity z i j b hi hj (interior_subset hb))

end Blocks

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
