import ConjectureE.BrauerGeometry.PicardLogarithm

/-! # Integral cohomology class of a holomorphic line bundle -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ComplexPoints
namespace ConjectureE.BrauerGeometry.Picard
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Complex
open GeometricCohomology.Godement
namespace Logarithm
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {M ι : Type} [TopologicalSpace M] {A : Arcs M}
    {x : M} {f g : M → ℂ}

variable {L B C : Line A ι} {i j : ι}

theorem log_hol (t : ι → M → ℂ)
    (ht : ∀ i j x, x ∈ L.U i → x ∈ L.U j → exp (t i x - t j x) = L.g i j x)
    (hi : x ∈ L.U i) (hj : x ∈ L.U j) :
    ∀ᶠ y in 𝓝 x, HolAt A (fun z => exp ((t i - t j) z)) y := by
  have E : Hol A (fun z => exp ((t i - t j) z)) (L.U i ∩ L.U j) :=
    (L.hol i j).congr ((L.opened i).inter (L.opened j)) (fun z hz => (ht i j z hz.1 hz.2).symm)
  exact ((L.opened i).inter (L.opened j)).eventually_mem ⟨hi,hj⟩ |>.mono E

/-- At each point these integer germs record a branch of the logarithm.
Their individual residues agree wherever the analytic charts overlap. -/
structure Witness (L : Line A ι) (w : (periods M).H 2) where
  t : ι → M → ℂ
  z : ι → (periods M).shift.Raw
  W : (periods M).shift.shift.sections
  exp_eq : ∀ i j x, x ∈ L.U i → x ∈ L.U j → exp (t i x - t j x) = L.g i j x
  correct : ∀ i j x, x ∈ L.U i → x ∈ L.U j →
    Correct A (t i - t j) x ((z i - z j) x)
  lift : ∀ i x, x ∈ L.U i → (periods M).shift.residue x (z i) = W.val x
  cls : (periods M).cls 2 W = w

theorem witness (L : Line A ι) : ∃ w, Nonempty (Witness L w) := by
  classical
  choose a ha using L.covered
  let t (i : ι) (x : M) := log (L.g i (a x) x)
  have ht (i j : ι) (x : M) (hi : x ∈ L.U i) (hj : x ∈ L.U j) :
      exp (t i x - t j x) = L.g i j x := by
    unfold t
    rw [exp_sub,
      exp_log (L.nonzero hi (ha x)),exp_log (L.nonzero hj (ha x)),
      div_eq_iff (L.nonzero hj (ha x)),L.cocycle i j (a x) x hi hj (ha x)]
  have ex (i : ι) (x : M) : ∃ v, x ∈ L.U i → Correct A (t i - t (a x)) x v := by
    by_cases h : x ∈ L.U i
    · obtain ⟨u,hu⟩ := correcting_log _ (log_hol t ht h (ha x))
      exact ⟨_,fun _ => ⟨u,rfl,hu.self_of_nhds⟩⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose z hz using ex
  have hc (i j : ι) (x : M) (hi : x ∈ L.U i) (hj : x ∈ L.U j) :
      Correct A (t i - t j) x ((z i - z j) x) := by
    have h := (hz i x hi).sub (hz j x hj)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  let w := fun x => (periods M).shift.residue x (z (a x))
  have hl (i : ι) (x : M) (hi : x ∈ L.U i) :
      (periods M).shift.residue x (z i) = w x := by
    apply sub_eq_zero.mp
    unfold w
    rw [← map_sub,System.residue_zero]
    apply regular_of_correct (log_hol t ht hi (ha x))
    filter_upwards [(L.opened i).mem_nhds hi,(L.opened (a x)).mem_nhds (ha x)]
      with y h h' using hc _ _ y h h'
  have hw : w ∈ (periods M).shift.shift.sections := by
    intro x
    refine ⟨z (a x),?_⟩
    filter_upwards [(L.opened (a x)).mem_nhds (ha x)] with y hy using hl _ y hy
  exact ⟨_,⟨⟨t,z,⟨w,hw⟩,ht,hc,hl,rfl⟩⟩⟩

theorem Witness.sub {v w : (periods M).H 2} (h : Witness L v) (g : Witness B w)
    (hU : ∀ i, C.U i ⊆ L.U i ∩ B.U i)
    (hD : ∀ i j x, x ∈ C.U i → x ∈ C.U j → C.g i j x = L.g i j x / B.g i j x) :
    Nonempty (Witness C (v-w)) := by
  refine ⟨⟨h.t - g.t,h.z - g.z,h.W - g.W,?_,?_,?_,?_⟩⟩
  · intro i j x hi hj
    obtain ⟨hi',hi''⟩ := hU i hi
    obtain ⟨hj',hj''⟩ := hU j hj
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm,exp_sub,h.exp_eq i j x hi' hj',g.exp_eq i j x hi'' hj'',hD i j x hi hj]
  · intro i j x hi hj
    obtain ⟨hi',hi''⟩ := hU i hi
    obtain ⟨hj',hj''⟩ := hU j hj
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm,sub_sub_sub_comm (h.z i x)]
    exact (h.correct i j x hi' hj').sub (g.correct i j x hi'' hj'')
  · intro i x hi
    rw [Pi.sub_apply,map_sub,h.lift i x (hU i hi).1,g.lift i x (hU i hi).2]
    rfl
  · exact (map_sub ((periods M).cls 2) h.W g.W).trans (congrArg₂ (·-·) h.cls g.cls)

end
end Logarithm
end ConjectureE.BrauerGeometry.Picard
