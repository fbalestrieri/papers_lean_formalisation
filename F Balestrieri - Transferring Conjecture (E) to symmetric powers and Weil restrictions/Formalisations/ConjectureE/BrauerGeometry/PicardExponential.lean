import ConjectureE.BrauerGeometry.PicardObstruction

/-! # Lifting integral Chern class zero to a holomorphic trivialisation -/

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

variable {L : Line A ι}

/-- An ordinary holomorphic trivialization, recorded in bundle coordinates. -/
def Trivial (L : Line A ι) : Prop :=
  ∃ s : ι → M → ℂ, (∀ i, Hol A (s i) (L.U i)) ∧
    (∀ i x, x ∈ L.U i → s i x ≠ 0) ∧
    ∀ i j x, x ∈ L.U i → x ∈ L.U j → s i x = L.g i j x * s j x

theorem Witness.local_log (h : Witness L 0) :
    ∃ (V : M → Set M) (b : M → M → ℂ) (a : M → ι),
      (∀ x, IsOpen (V x)) ∧ (∀ x, x ∈ V x) ∧ (∀ x, V x ⊆ L.U (a x)) ∧
      (∀ x y, exp (b x y) = exp (h.t (a x) y)) ∧
      ∀ x y, Hol A (b x - b y) (V x ∩ V y) := by
  obtain ⟨z,hz⟩ := ((periods M).cls_zero_succ 1 _).mp h.cls
  change (periods M).shift.Raw at z
  choose a ha using L.covered
  have E (x : M) : ∃ (u : M → ℤ) (V : Set M), IsOpen V ∧ x ∈ V ∧ V ⊆ L.U (a x) ∧
      ∀ y ∈ V, (periods M).residue y u = (h.z (a x) - z) y := by
    have H : h.z (a x) - z ∈ (periods M).shift.regular x := by
      rw [← System.residue_zero,map_sub,h.lift _ _ (ha x)]
      exact sub_eq_zero.mpr (congrArg (fun w : (periods M).shift.shift.sections => w.val x) hz.symm)
    obtain ⟨u,hu⟩ := H
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp
      (inter_mem ((L.opened (a x)).mem_nhds (ha x)) hu)
    exact ⟨u,V,ho,hx,fun _ hy => (hV hy).1,fun _ hy => (hV hy).2⟩
  choose u V ho hx hv he using E
  refine ⟨V,fun x => adjust (h.t (a x)) (u x),a,ho,hx,hv,fun _ _ => exp_adjust ..,?_⟩
  intro x y t ht
  rw [← adjust_sub]
  apply Correct.hol
  rw [map_sub,he _ _ ht.1,he _ _ ht.2]
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  exact h.correct _ _ t (hv _ ht.1) (hv _ ht.2)

theorem Witness.trivial {X : Scheme.{0}} {p : X ⟶ Spec CField}
    [CompactSpace (Pt p)] {L : Line (arcs p) ι} (h : Witness L 0) (hc : CocycleZero p) :
    Trivial L := by
  classical
  obtain ⟨V,b,a,ho,hx,hv,he,hb⟩ := h.local_log
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover V ho (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  let U := fun i : J => V i.val
  have hU (x : Pt p) : ∃ i : J, x ∈ U i := by
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨f,hf,hs⟩ := hc J U (fun i => ho i.val) hU (fun i j => b i.val - b j.val)
    (fun i j => hb i.val j.val) (fun _ _ _ _ _ _ _ => sub_add_sub_cancel ..)
  choose c hc' using hU
  let d := fun x => b (c x).val x - f (c x) x
  have hd (i : J) (x : Pt p) (hi : x ∈ U i) : d x = b i.val x - f i x := by
    unfold d
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm]
    exact sub_eq_zero.mpr (hs (c x) i x (hc' x) hi)
  let s := fun i x => exp (h.t i x - d x)
  refine ⟨s,?_,fun _ _ _ => exp_ne_zero _,?_⟩
  · intro i x hi
    let j := c x
    have hj : x ∈ U j := hc' x
    have hh : HolAt (arcs p) (fun y => L.g i (a j.val) y * exp (f j y)) x :=
      HolAt.mul (L.hol _ _ x ⟨hi,hv _ hj⟩) ((mapAt_analytic analyticAt_cexp).comp (hf j x hj))
    apply hh.congr
    filter_upwards [(L.opened i).mem_nhds hi,(ho j.val).mem_nhds hj] with y hy hy'
    rw [← h.exp_eq _ _ y hy (hv _ hy')]
    unfold s
    rw [hd j y hy',sub_sub_eq_add_sub,add_sub_right_comm,exp_add,
      exp_sub,exp_sub,he]
  · intro i j x hi hj
    unfold s
    rw [← h.exp_eq i j x hi hj,← exp_add,sub_add_sub_cancel]

end
end Logarithm
end ConjectureE.BrauerGeometry.Picard
