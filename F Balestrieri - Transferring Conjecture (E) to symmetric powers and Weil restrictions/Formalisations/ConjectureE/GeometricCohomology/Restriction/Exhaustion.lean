import ConjectureE.GeometricCohomology.Restriction.ChartExactness

/-! # Compact sublevels and critical levels of supports -/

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

variable {F : X → ℝ} {r : ℝ}

def lower (A : Set X) (F : X → ℝ) (r : ℝ) : Set X :=
  {z | z ∈ A ∧ F z ≤ r}

def below (A : Set X) (F : X → ℝ) (r : ℝ) : Set X :=
  {z | z ∈ A ∧ F z < r}

def level (A : Set X) (F : X → ℝ) (r : ℝ) : Set X :=
  {z | z ∈ A ∧ F z = r}

structure Exhaustion (A : Set X) (F : X → ℝ) : Prop where
  opened : IsOpen A
  continuous : ContinuousOn F A
  positive : ∀ z ∈ A, 0 ≤ F z
  compact : ∀ r, IsCompact (lower A F r)

theorem lower_mono {s : ℝ} (h : r ≤ s) : lower A F r ⊆ lower A F s :=
  fun _ hz => ⟨hz.1,hz.2.trans h⟩

theorem Exhaustion.open_below (h : Exhaustion A F) (r : ℝ) : IsOpen (below A F r) :=
  h.continuous.isOpen_inter_preimage h.opened isOpen_Iio

theorem Exhaustion.compact_level (h : Exhaustion A F) (r : ℝ) : IsCompact (level A F r) := by
  have he : level A F r = lower A F r \ below A F r := by
    ext z
    constructor
    · exact fun hz => ⟨⟨hz.1,hz.2.le⟩,fun e => hz.2.not_lt e.2⟩
    exact fun hz => ⟨hz.1.1,hz.1.2.antisymm (not_lt.mp fun e => hz.2 ⟨hz.1.1,e⟩)⟩
  rw [he]
  exact (h.compact r).diff (h.open_below r)

theorem Exhaustion.near (h : Exhaustion A F) (ho : IsOpen B) (i : level A F r ⊆ B) :
    ∃ s > r, lower A F s ⊆ below A F r ∪ B := by
  let D := lower A F (r+1) \ (below A F r ∪ B)
  have hc : IsCompact D := (h.compact _).diff ((h.open_below _).union ho)
  rcases D.eq_empty_or_nonempty with hd|hd
  · exact ⟨r+1,by linarith,Set.diff_eq_empty.mp hd⟩
  obtain ⟨z,hz,he⟩ := hc.exists_isMinOn hd (h.continuous.mono (fun _ hx => hx.1.1))
  have hr : r < F z := by
    by_contra! e
    rcases e.eq_or_lt with e|e
    · exact hz.2 (.inr (i ⟨hz.1.1,e⟩))
    exact hz.2 (.inl ⟨hz.1.1,e⟩)
  obtain ⟨s,hs,h'⟩ := exists_between hr
  refine ⟨s,hs,?_⟩
  intro y hy
  by_contra e
  have hD : y ∈ D := ⟨lower_mono (h'.le.trans hz.1.2) hy,e⟩
  exact h'.not_ge ((he hD).trans hy.2)

def admissible (F : X → ℝ) (u : Hc A K n) : Set ℝ :=
  {r | ∃ x : closedForms A K n, hc x = u ∧ supp x.val ⊆ lower A F r}

theorem nonempty_support (x : closedForms A K (n+1)) (h : hc x ≠ 0) : (supp x.val).Nonempty := by
  by_contra! e
  have he : ZeroOn x.val Set.univ := ZeroOn.univ.mpr (by rw [e])
  obtain ⟨y,hy,hd⟩ := germs_primitive he x.property.1
  exact h ((hc_zero x).mpr ⟨y,(ZeroOn.univ.mp hy).trans (Set.empty_subset _),hd⟩)

theorem Exhaustion.bound (h : Exhaustion A F) {u : Hc A K (n+1)} (hu : u ≠ 0) :
    BddBelow (admissible F u) := by
  refine ⟨0,?_⟩
  rintro r ⟨x,rfl,hx⟩
  obtain ⟨z,hz⟩ := nonempty_support x hu
  exact (h.positive z (hx hz).1).trans (hx hz).2

variable [CompactSpace X]

theorem Exhaustion.exists_support (h : Exhaustion A F) {u : Hc A K (n+1)} (hu : u ≠ 0) :
    (admissible F u).Nonempty := by
  obtain ⟨x,rfl⟩ := (exactForms _ _ _).mkQ_surjective u
  obtain ⟨z,_,he⟩ := (closed x.val).isCompact.exists_isMaxOn (nonempty_support x hu)
    (h.continuous.mono x.property.2)
  exact ⟨F z,x,rfl,fun _ hz => ⟨x.property.2 hz,he hz⟩⟩

theorem Exhaustion.strict (h : Exhaustion A F) {x : closedForms A K (n+1)}
    (hu : hc x ≠ 0) (hx : supp x.val ⊆ below A F r) : sInf (admissible F (hc x)) < r := by
  obtain ⟨z,hz,he⟩ := (closed x.val).isCompact.exists_isMaxOn (nonempty_support x hu)
    (h.continuous.mono x.property.2)
  exact lt_of_le_of_lt (csInf_le (h.bound hu)
    ⟨x,rfl,fun _ hz => ⟨x.property.2 hz,he hz⟩⟩) (hx hz).2

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
