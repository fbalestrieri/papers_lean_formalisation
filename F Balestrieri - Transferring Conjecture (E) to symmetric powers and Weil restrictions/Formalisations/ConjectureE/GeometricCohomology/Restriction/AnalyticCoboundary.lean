import ConjectureE.GeometricCohomology.Restriction.CompactFrames

/-! # Continuous Čech coboundaries over compact covers -/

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

def entry (z : P.cycles) (i j : J) := ev (z.val i j)

theorem identity (z : P.cycles) (i j k : J) (hi : x ∈ P.K i) (hj : x ∈ P.K j)
    (hk : x ∈ P.K k) :
    entry z i j x + L.g (v i) (v j) x * entry z j k x = entry z i k x := z.2 _ _ _ _ hi hj hk

theorem entry_add (z w : P.cycles) {i j : J} (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    entry (z + w) i j x = entry z i j x + entry w i j x :=
  space.add (z.val i j) (w.val i j) ⟨hi,hj⟩

theorem entry_smul (a : ℂ) (z : P.cycles) {i j : J} (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    entry (a • z) i j x = a * entry z i j x :=
  space.smul a (z.val i j) ⟨hi,hj⟩

theorem cycles_ext {z w : P.cycles}
    (h : ∀ i j x, x ∈ P.K i → x ∈ P.K j → entry z i j x = entry w i j x) :
    z = w :=
  Subtype.ext (funext fun i => funext fun j => space.ext fun x hx => h i j x hx.1 hx.2)

variable (P) in
def ofFunctions (c : J → J → M → ℂ)
    (hc : ∀ i j, ContinuousOn (c i j) (P.K i ∩ P.K j))
    (hh : ∀ i j, Hol A (c i j) (interior (P.K i ∩ P.K j)))
    (he : ∀ i j k x, x ∈ P.K i → x ∈ P.K j → x ∈ P.K k →
      c i j x + L.g (v i) (v j) x * c j k x = c i k x) : P.cycles := by
  refine ⟨fun i j => lift _ (hc i j) (hh i j),?_⟩
  intro i j k x hi hj hk
  rw [space.lift_apply (show x ∈ P.K i ∩ P.K j from ⟨hi,hj⟩),
    space.lift_apply (show x ∈ P.K j ∩ P.K k from ⟨hj,hk⟩),
    space.lift_apply (show x ∈ P.K i ∩ P.K k from ⟨hi,hk⟩)]
  exact he _ _ _ _ hi hj hk

theorem ofFunctions_entry {c : J → J → M → ℂ} {hc hh he} {i j : J}
    (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    entry (P.ofFunctions c hc hh he) i j x = c i j x :=
  lift_apply (f := c i j) (h := hc i j) (k := hh i j) ⟨hi,hj⟩

def boundary (s : P.Cozero) : P.cycles :=
  P.ofFunctions (fun i j x => ev (s i) x - L.g (v i) (v j) x * ev (s j) x)
    (fun i j => ((cont _).mono Set.inter_subset_left).sub
      ((P.hol i j).continuousOn.mul ((cont _).mono Set.inter_subset_right)))
    (fun i j => ((space.hol _).mono (interior_mono Set.inter_subset_left)).sub
      (((P.hol i j).mono interior_subset).mul ((space.hol _).mono
        (interior_mono Set.inter_subset_right))))
    (by
      intro i j k x hi hj hk
      rw [mul_sub,← mul_assoc,L.cocycle _ _ _ _ (P.inside i hi) (P.inside j hj) (P.inside k hk)]
      ring)

theorem boundary_entry (s : P.Cozero) {i j : J} (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    entry (boundary s) i j x = ev (s i) x - L.g (v i) (v j) x * ev (s j) x :=
  ofFunctions_entry hi hj

variable (P) in
def diff : P.Cozero →ₗ[ℂ] P.cycles where
  toFun := boundary
  map_add' s t := by
    refine cycles_ext fun i j x hi hj => ?_
    rw [entry_add _ _ hi hj,boundary_entry _ hi hj,boundary_entry _ hi hj,
      boundary_entry _ hi hj,Pi.add_apply,Pi.add_apply,space.add _ _ hi,space.add _ _ hj]
    ring
  map_smul' a s := by
    refine cycles_ext fun i j x hi hj => ?_
    rw [RingHom.id_apply,entry_smul _ _ hi hj,boundary_entry _ hi hj,boundary_entry _ hi hj,
      Pi.smul_apply,Pi.smul_apply,space.smul _ _ hi,space.smul _ _ hj]
    ring

variable (P) in
def transitions : P.Coone := fun i j =>
  space.lift _ (P.hol i j).continuousOn ((P.hol i j).mono interior_subset)

variable [T2Space M] [Fintype J]

theorem coone_bound (s : P.Coone) {i j : J} (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    ‖ev (s i j) x‖ ≤ ‖s‖ :=
  (norm_ev (s i j) ⟨hi,hj⟩).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))

theorem transition_bound {i j : J} (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    ‖L.g (v i) (v j) x‖ ≤ ‖P.transitions‖ := by
  have he := coone_bound P.transitions hi hj
  unfold transitions at he
  rw [space.lift_apply (show x ∈ P.K i ∩ P.K j from ⟨hi,hj⟩)] at he
  exact he

theorem cycles_bound (z : P.cycles) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j x, x ∈ P.K i → x ∈ P.K j → ‖entry z i j x‖ ≤ r) : ‖z‖ ≤ r := by
  change ‖z.val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hr).mpr fun j =>
    space.norm_le _ hr fun x hx => h _ _ x hx.1 hx.2

variable (P) in
def delta : P.Cozero →L[ℂ] P.cycles :=
  LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := P.Cozero) (F := P.cycles)
    (σ := RingHom.id ℂ) P.diff (1 + ‖P.transitions‖) fun (s : P.Cozero) => by
    refine cycles_bound (P.diff s) (r := (1 + ‖P.transitions‖) * ‖s‖) (by positivity) fun i j x hi hj => ?_
    change ‖entry (boundary s) i j x‖ ≤ _
    rw [boundary_entry _ hi hj,add_mul,one_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add ((norm_ev _ hi).trans (norm_le_pi_norm _ _)) (mul_le_mul
      (transition_bound hi hj) ((norm_ev _ hj).trans (norm_le_pi_norm _ _))
        (norm_nonneg _) (norm_nonneg _))

theorem delta_entry (s : P.Cozero) {i j : J} (hi : x ∈ P.K i) (hj : x ∈ P.K j) :
    entry (P.delta s) i j x = ev (s i) x - L.g (v i) (v j) x * ev (s j) x :=
  boundary_entry s hi hj

end Blocks

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
