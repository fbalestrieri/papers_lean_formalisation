import ConjectureE.GeometricCohomology.Restriction.Exhaustion

/-! # Lowering the support of a class through a compact level -/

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

variable {F : X → ℝ} {r : ℝ} [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
theorem support_complement (hA : IsClosed A) {x : SC X K n} :
    RelativeOn x Set.univ Aᶜ ↔ supp x ⊆ A := by
  rw [RelativeOn.open_iff hA.isOpen_compl,Set.univ_inter]
  exact ⟨fun h z hz => by by_contra e; exact h z e hz,fun h _ hy e => hy (h e)⟩

theorem lower_support (hB : IsClosed B) (hD : IsOpen D) (i : A ⊆ D) (hA : IsClosed A)
    {x : SC X K (n+1)} (hx : supp x ⊆ B) (e : ExactOn x D Bᶜ) :
    ∃ z : SC X K n, supp z ⊆ B ∧ supp (x - deriv z) ⊆ B \ A := by
  obtain ⟨y,hy,he⟩ := ExactOn.succ.mp e
  obtain ⟨z,hz,hD',hz'⟩ := trim hA hD i y
  have hb : supp z ⊆ B := (support_complement hB).mp ((hz.relative hy).of_support hD')
  have ha := (he.mono i).deriv_replace hz'
  exact ⟨z,hb,fun p hp => ⟨(supp_sub _ _ hp).elim (@hx _) (fun h => hb (supp_deriv _ h)),
    fun h => ha p h hp⟩⟩

/-- If all relative germs are locally exact at each level, with uniform
control for nearby higher levels, then compactly supported cohomology in
positive degree vanishes. The argument does not require the critical
points of the exhaustion to be isolated. -/
theorem Exhaustion.vanish (h : Exhaustion A F)
    (hl : ∀ r, Local (fun t => (lower A F t)ᶜ) r K (n+1) (level A F r)) :
    Subsingleton (Hc A K (n+1)) := by
  have e (u : Hc A K (n+1)) : u = 0 := by
    by_contra hu
    let r := sInf (admissible F u)
    obtain ⟨U,s,ho,hi,hs,he⟩ := (hl r).compact (h.compact_level r) isOpen_univ
      (Set.subset_univ _)
    obtain ⟨V,hV,hv,i⟩ := normal_exists_closure_subset (h.compact_level r).isClosed ho hi
    obtain ⟨b,hb,hb'⟩ := h.near hV hv
    obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt (h.exists_support hu) (lt_min hs hb)
    have hrt : r ≤ t := csInf_le (h.bound hu) ht
    obtain ⟨x,hx,hx'⟩ := ht
    have hclosed := (h.compact t).isClosed
    have hy := he t hrt (ht'.trans_le (min_le_left _ _)) x.val
      (ZeroOn.of_eq x.property.1) ((support_complement hclosed).mpr hx')
    obtain ⟨z,hz,hz'⟩ := lower_support hclosed ho i isClosed_closure hx' hy
    have ha : supp z ⊆ A := fun _ h => (hz h).1
    let y : closedForms A K (n+1) := x - intoClosed A K (n+1) ⟨z,ha⟩
    have ey : hc y = u := by
      unfold y
      rw [Support.hc,map_sub,show (exactForms A K _).mkQ x = _ from hx,
        show (exactForms A K _).mkQ (intoClosed A K (n+1) ⟨z,ha⟩) = 0 from
          (hc_zero _).mpr ⟨z,ha,rfl⟩,sub_zero]
    have hl : supp y.val ⊆ below A F r := by
      intro q hq
      obtain ⟨h₁,h₂⟩ := hz' hq
      exact (hb' (lower_mono (ht'.le.trans (min_le_right _ _)) h₁)).resolve_right
        (fun h => h₂ (subset_closure h))
    have hh := h.strict (x := y) (by rwa [ey]) hl
    rw [ey] at hh
    exact lt_irrefl _ hh
  exact ⟨fun u v => (e u).trans (e v).symm⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
