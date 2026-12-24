import ConjectureE.GeometricCohomology.Restriction.RelativeCorrection

/-! # Uniform relative exactness near a compact set -/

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

variable {L : ℝ → Set X} {r : ℝ}

/-- A fixed smaller neighborhood and a fixed interval of levels suffice
simultaneously for all relative cocycles in this degree. -/
def Uniform (L : ℝ → Set X) (r : ℝ) (K : Type) [CommRing K] (n : ℕ) (W A : Set X) : Prop :=
  ∃ (V : Set X) (s : ℝ), IsOpen V ∧ A ⊆ V ∧ r < s ∧
    ∀ t, r ≤ t → t < s → ∀ x : SC X K n, ZeroOn (deriv x) W → RelativeOn x W (L t) →
      ExactOn x V (L t)

def Local (L : ℝ → Set X) (r : ℝ) (K : Type) [CommRing K] (n : ℕ) (A : Set X) : Prop :=
  ∀ m ≤ n, ∀ z ∈ A, ∀ W, IsOpen W → z ∈ W → Uniform L r K m W {z}

theorem Uniform.mono (h : Uniform L r K n D A) (i : B ⊆ A) : Uniform L r K n D B := by
  obtain ⟨V,s,ho,he,hs,h⟩ := h
  exact ⟨V,s,ho,i.trans he,hs,h⟩

theorem Uniform.empty : Uniform L r K n D ∅ := by
  refine ⟨∅,r+1,isOpen_empty,Set.Subset.rfl,by linarith,?_⟩
  exact fun _ _ _ _ _ _ => ExactOn.of_zero (fun _ hz => False.elim hz)

theorem Uniform.union_zero (a : Uniform L r K 0 D A) (b : Uniform L r K 0 D B) :
    Uniform L r K 0 D (A ∪ B) := by
  obtain ⟨U,s,hu,i,hs,pa⟩ := a
  obtain ⟨V,t,hv,j,ht,pb⟩ := b
  refine ⟨U ∪ V,min s t,hu.union hv,Set.union_subset_union i j,lt_min hs ht,?_⟩
  intro u hr h x hx he
  exact ExactOn.of_zero ((pa u hr (h.trans_le (min_le_left _ _)) x hx he).zero.union
    (pb u hr (h.trans_le (min_le_right _ _)) x hx he).zero)

variable [CompactSpace X] [T2Space X]

theorem Uniform.union_succ (hA : IsCompact A) (hB : IsCompact B)
    (a : Uniform L r K (n+1) D A) (b : Uniform L r K (n+1) D B)
    (h : ∀ U, IsOpen U → A ∩ B ⊆ U → Uniform L r K n U (A ∩ B)) :
    Uniform L r K (n+1) D (A ∪ B) := by
  obtain ⟨U,s,hu,i,hs,pa⟩ := a
  obtain ⟨V,t,hv,j,ht,pb⟩ := b
  obtain ⟨W,q,hw,k,hq,pc⟩ := h _ (hu.inter hv) (Set.inter_subset_inter i j)
  obtain ⟨E,F,hE,hF,h₁,h₂,iE,iF,iW⟩ := shrink_overlap hA hB hu hv i j hw k
  obtain ⟨P,hP,hp,ip⟩ := normal_exists_closure_subset hA.isClosed hE h₁
  obtain ⟨Q,hQ,hq',iq⟩ := normal_exists_closure_subset hB.isClosed hF h₂
  refine ⟨P ∪ Q,min s (min t q),hP.union hQ,Set.union_subset_union hp hq',
    lt_min hs (lt_min ht hq),?_⟩
  intro v hr he x hx hy
  obtain ⟨es,et,eq⟩ := (show v < s ∧ v < t ∧ v < q by simpa only [lt_min_iff] using he)
  obtain ⟨y,h₁,e₁⟩ := ExactOn.succ.mp (pa v hr es x hx hy)
  obtain ⟨z,h₂,e₂⟩ := ExactOn.succ.mp (pb v hr et x hx hy)
  have hc := pc v hr eq (y-z) (transition e₁ e₂)
    ((h₁.mono Set.inter_subset_left).sub (h₂.mono Set.inter_subset_right))
  have p := ip.trans iE
  have q := iq.trans iF
  exact (correct isClosed_closure isClosed_closure hw
    ((Set.inter_subset_inter ip iq).trans iW) (h₁.mono p) (e₁.mono p)
      (h₂.mono q) (e₂.mono q) hc).mono (Set.union_subset_union subset_closure subset_closure)

theorem Local.compact (h : Local L r K n A) (ha : IsCompact A) (ho : IsOpen D)
    (i : A ⊆ D) : Uniform L r K n D A := by
  induction n generalizing A D with
  | zero =>
    refine compact_pieces ha Uniform.empty (fun j u => u.mono j)
      (fun _ _ => Uniform.union_zero) ?_
    intro z hz
    obtain ⟨V,s,hv,hz,hs,he⟩ := h 0 le_rfl z hz _ ho (i hz)
    exact ⟨V,hv,hz (Set.mem_singleton _),V,s,hv,Set.Subset.rfl,hs,he⟩
  | succ n ih =>
    suffices he : Uniform L r K (n+1) D (A ∩ A) by rwa [Set.inter_self] at he
    refine compact_pieces ha (P := fun B => Uniform L r K (n+1) D (B ∩ A)) ?_ ?_ ?_ ?_
    · exact Uniform.empty.mono Set.inter_subset_left
    · exact fun j u => u.mono (Set.inter_subset_inter j Set.Subset.rfl)
    · intro B C hB hC p q
      rw [Set.union_inter_distrib_right]
      have hb := hB.inter_right ha.isClosed
      have hc := hC.inter_right ha.isClosed
      refine Uniform.union_succ hb hc p q ?_
      intro W hw he
      exact ih (fun m hm z hz => h m (hm.trans (Nat.le_succ n)) z hz.1.2)
        (hb.inter_right hc.isClosed) hw he
    intro z hz
    obtain ⟨V,s,hv,hz,hs,he⟩ := h _ le_rfl z hz _ ho (i hz)
    exact ⟨V,hv,hz (Set.mem_singleton _),V,s,hv,Set.inter_subset_left,hs,he⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
