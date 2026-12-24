import ConjectureE.Hilbert.SeparableCentres
import ConjectureE.Hilbert.LocalProgressions

/-! # Hilbert specialization with weak approximation for rational parameters -/

open Filter Polynomial
namespace ConjectureE.Hilbert
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι I : Type} [Finite ι] [Finite I]
  {F : I → (Parameters ι)[X]} {P : Parameters ι}

/-- A mixed weak approximation Hilbert theorem. Avoid simultaneously
all rational roots of finitely many monic, generically separable
polynomials without polynomial roots, inside any principal open. -/
theorem simultaneous (hp : P ≠ 0) (h : ∀ i, Obstruction (F i)) :
    DenseParameters P fun t => ∀ i (r : ℚ), eval r ((F i).map (MvPolynomial.eval t)) ≠ 0 := by
  intro B
  obtain ⟨Q,hq,sep⟩ := Generic.all fun i => (h i).centres
  obtain ⟨a,ha,ba⟩ := B.exists_good _ (mul_ne_zero hp hq)
  rw [_root_.map_mul,mul_ne_zero_iff] at ha
  obtain ⟨D,hd⟩ := small_directions B ba
  obtain ⟨R,hn,L⟩ := Generic.all fun i =>
    good_lines (F i) a (h i).monic (h i).avoids (sep a ha.2 i)
  obtain ⟨c,hc,dc⟩ := D.exists_good R hn
  obtain ⟨M,hm,hM⟩ := common_modulus _ B.finite
  have P0 : line a c P ≠ 0 := by
    intro e
    have H := DFunLike.congr_fun (eval_line a c 0) P
    rw [RingHom.comp_apply,e,_root_.map_zero,along_zero] at H
    exact ha.1 H.symm
  have T : Tendsto (fun n => M*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hm).trans (Nat.le_succ _)) tendsto_id
  obtain ⟨n,hg,he⟩ :=
    ((specialize_line (L c hc) hm).and_eventually (eventually_nonzero T P0)).exists
  let t : ℚ := (↑(M*n+1) : ℚ)⁻¹
  refine ⟨along a c t,?_,hd c dc t (hM n),?_⟩
  · rw [← eval_line]
    exact he
  intro i r hr
  apply hg
  refine ⟨i,r,?_⟩
  rw [line_fibre]
  exact hr

end
end ConjectureE.Hilbert
