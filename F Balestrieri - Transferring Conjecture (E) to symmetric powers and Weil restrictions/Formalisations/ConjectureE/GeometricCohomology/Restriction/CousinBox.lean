import ConjectureE.GeometricCohomology.Restriction.CousinGlue

/-! # The additive Cousin theorem on compact coordinate boxes -/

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

namespace Cousin
variable {ι : Type} {U : ι → Set (Vec n)} {c : ι → ι → Vec n → ℂ}
  {K : Set (Vec n)}

/-- A holomorphic additive cocycle for an arbitrary open cover of a compact
coordinate box is a coboundary on a neighbourhood of that box. -/
theorem box (hk : IsCompact K) (hb : Boxed K)
    (ho : ∀ i, IsOpen (U i)) (hh : ∀ i j, Hol (eucl (Vec n)) (c i j) (U i ∩ U j))
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x + c j k x = c i k x)
    (hi : K ⊆ ⋃ i, U i) : Solvable (eucl (Vec n)) U c K := by
  apply box_induction _ hk hb (fun _ i => solved_small ho hh hc (i.trans hi))
  · rintro S _ ⟨D,f,i,h⟩
    exact ⟨D,h.opened,i,fun _ j => ⟨D,f,j,h⟩⟩
  rintro S _ hS hB a d h ⟨D,f,i,hf⟩ ⟨E,g,j,hg⟩
  obtain ⟨F,hF,he⟩ := difference ho hf hg
  have ht : S ∩ {x | (a.get x).re = d} ⊆ D ∩ E :=
    fun x hx => ⟨i ⟨hx.1,le_of_eq hx.2⟩,j ⟨hx.1,ge_of_eq hx.2⟩⟩
  obtain ⟨s,l,r,hs,iS,hl,hr,hy,hz⟩ := rectangle_tube hB hS h (hf.opened.inter hg.opened) ht
  obtain ⟨L,R,u,v,hL,hR,il,ir,_,hu,hv,heq⟩ :=
    Rect.split hs (fun x _ => a.hol_get x) hF a.cont_put a.put_horizontal a.put_vertical
      a.put_get hz hl hr iS hy ⟨_,h.choose_spec.1⟩
  have H (x) (hx : x ∈ (D ∩ L) ∩ (E ∩ R)) (i) (hi : x ∈ U i) :
      u x - v x = f i x - g i x :=
    (heq x ⟨hx.1.2,hx.2.2⟩).trans (he x ⟨hx.1.1,hx.2.1⟩ i hi)
  obtain ⟨w,hw⟩ := glue ho (hf.restrict hL) (hg.restrict hR)
    (hu.mono Set.inter_subset_right) (hv.mono Set.inter_subset_right) H
  refine ⟨_,w,?_,hw⟩
  intro x hx
  rcases le_total (a.get x).re d with H | H
  · exact Or.inl ⟨i ⟨hx,H⟩,il ⟨hx,H⟩⟩
  exact Or.inr ⟨j ⟨hx,H⟩,ir ⟨hx,H⟩⟩

end Cousin

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
