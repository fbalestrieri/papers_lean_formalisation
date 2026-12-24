import ConjectureE.Hilbert.RootClusters

/-! # The polynomial family on a line of indeterminate direction -/

open Polynomial
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι : Type}

abbrev Parameters (ι : Type) := MvPolynomial ι ℚ

def along (a c : ι → ℚ) (t : ℚ) (i : ι) := a i + c i * t

def lineHom (a : ι → ℚ) : Parameters ι →+* (Parameters ι)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.C (a i)) + C (MvPolynomial.X i) * X)

def line (a c : ι → ℚ) : Parameters ι →+* ℚ[X] :=
  (mapRingHom (MvPolynomial.eval c)).comp (lineHom a)

theorem eval_line (a c : ι → ℚ) (t : ℚ) :
    (evalRingHom t).comp (line a c) = MvPolynomial.eval (along a c t) := by
  apply MvPolynomial.ringHom_ext <;> intro i <;>
    simp [line,lineHom,along,coe_mapRingHom,coe_evalRingHom]

theorem along_zero (a c : ι → ℚ) : along a c 0 = a := by
  funext i
  simp [along]

theorem lineHom_zero (a : ι → ℚ) :
    (evalRingHom 0).comp (lineHom a) = MvPolynomial.C.comp (MvPolynomial.eval a) := by
  apply MvPolynomial.ringHom_ext <;> intro i <;>
    simp [lineHom,coe_evalRingHom]

def untranslate (a : ι → ℚ) : Parameters ι →+* Parameters ι :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i - MvPolynomial.C (a i))

theorem lineHom_one (a : ι → ℚ) :
    ((untranslate a).comp (evalRingHom 1)).comp (lineHom a) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext <;> intro i <;>
    simp [lineHom,untranslate,coe_evalRingHom]

variable (F : (Parameters ι)[X]) (a c : ι → ℚ)

theorem line_fibre (t : ℚ) :
    fibre (F.map (line a c)) t = F.map (MvPolynomial.eval (along a c t)) := by
  rw [fibre,map_map,eval_line]

theorem universal_zero :
    fibre (F.map (lineHom a)) 0 = (F.map (MvPolynomial.eval a)).map MvPolynomial.C := by
  rw [fibre,map_map,lineHom_zero,map_map]

theorem nonzero_at_one (h : ∀ u, eval u F ≠ 0) (u : (Parameters ι)[X]) :
    eval 1 (eval u (F.map (lineHom a))) ≠ 0 := by
  intro e
  have H := eval_map_apply (p := F.map (lineHom a)) ((untranslate a).comp (evalRingHom 1)) u
  rw [map_map,lineHom_one,map_id,RingHom.comp_apply,RingHom.comp_apply,coe_evalRingHom,e,_root_.map_zero] at H
  exact h _ H

def lineDegree : ℕ :=
  (F.map (lineHom a)).support.sup fun i => ((F.map (lineHom a)).coeff i).natDegree

theorem degree_on_line (i : ℕ) : ((F.map (line a c)).coeff i).natDegree ≤ lineDegree F a := by
  rw [line,← map_map,coeff_map,coe_mapRingHom]
  apply natDegree_map_le.trans
  by_cases hi : i ∈ (F.map (lineHom a)).support
  · exact Finset.le_sup (f := fun i => ((F.map (lineHom a)).coeff i).natDegree) hi
  rw [notMem_support_iff.mp hi,natDegree_zero]
  exact Nat.zero_le _

/-- A property holding away from a single proper hypersurface. -/
def Generic (H : (ι → ℚ) → Prop) : Prop :=
  ∃ P : Parameters ι, P ≠ 0 ∧ ∀ c, MvPolynomial.eval c P ≠ 0 → H c

theorem Generic.mono {H G : (ι → ℚ) → Prop} (h : Generic H) (f : ∀ c, H c → G c) :
    Generic G := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨P,hP,fun c hc => f c (h c hc)⟩

theorem Generic.all {I : Type} [Finite I] {H : I → (ι → ℚ) → Prop}
    (h : ∀ i, Generic (H i)) : Generic fun c => ∀ i, H i c := by
  letI := Fintype.ofFinite I
  unfold Generic at *
  choose P hp he using h
  refine ⟨∏ i, P i,Finset.prod_ne_zero_iff.mpr fun i _ => hp i,fun c hc i => he i c ?_⟩
  rw [_root_.map_prod,Finset.prod_ne_zero_iff] at hc
  exact hc i (Finset.mem_univ _)

theorem jet_obstruction (h : ∀ u, eval u F ≠ 0)
    (s : (F.map (MvPolynomial.eval a)).Separable)
    {r : ℚ} (hr : eval r (F.map (MvPolynomial.eval a)) = 0) :
    Generic fun c => ∃ u, Jet (F.map (line a c)) r (lineDegree F a) u ∧
      eval u (F.map (line a c)) ≠ 0 := by
  have he : eval (MvPolynomial.C r) (fibre (F.map (lineHom a)) 0) = 0 := by
    rw [universal_zero,eval_map_apply,hr,_root_.map_zero]
  have hs : (fibre (F.map (lineHom a)) 0).Separable := by
    rw [universal_zero]
    exact s.map
  obtain ⟨u,j⟩ := jets _ _ he (simple_root hs he) (lineDegree F a)
  refine ⟨_,nonzero_at_one F a h u,fun c hc => ?_⟩
  have J := j.map (MvPolynomial.eval c)
  rw [map_map,MvPolynomial.eval_C] at J
  refine ⟨_,J,fun e => hc ?_⟩
  rw [← eval_map_apply,_root_.map_one,← coe_mapRingHom,← eval_map_apply,map_map]
  rw [show eval (mapRingHom (MvPolynomial.eval c) u)
    (F.map ((mapRingHom (MvPolynomial.eval c)).comp (lineHom a))) = 0 from e,eval_zero]

theorem good_lines (m : F.Monic) (h : ∀ u, eval u F ≠ 0)
    (s : (F.map (MvPolynomial.eval a)).Separable) :
    Generic fun c => GoodLine (F.map (line a c)) (lineDegree F a) := by
  let R := {r : ℚ | (F.map (MvPolynomial.eval a)).IsRoot r}
  letI : Finite R := (finite_setOf_isRoot (m.map _).ne_zero).to_subtype
  apply (Generic.all (fun r : R => jet_obstruction F a h s (r := r.val) r.property)).mono
  intro c hc
  refine ⟨m.map _,by rwa [line_fibre,along_zero],degree_on_line F a c,?_⟩
  intro r hr
  rw [line_fibre,along_zero] at hr
  exact hc ⟨r,hr⟩

end
end ConjectureE.Hilbert
