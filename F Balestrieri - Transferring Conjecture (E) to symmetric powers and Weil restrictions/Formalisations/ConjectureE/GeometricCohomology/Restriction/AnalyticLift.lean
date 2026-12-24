import ConjectureE.GeometricCohomology.Restriction.AnalyticTwist

/-! # Division of cocycles and lifting across a hyperplane -/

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

namespace Adapted

variable {T : Twist A ι} {j : Arrow B A} (D : Adapted T j) {k : ℕ}

def coboundary (U : Line A ι) (s : ι → M → ℂ) (hs : ∀ i, Hol A (s i) (U.U i)) :
    U.cycles := by
  refine ⟨fun i b x => s i x - U.g i b x * s b x,fun i b =>
    ((hs i).mono Set.inter_subset_left).sub
      ((U.hol _ _).mul ((hs b).mono Set.inter_subset_right)),?_⟩
  intro i b l x hi hb hl
  dsimp only
  rw [mul_sub,← mul_assoc,U.cocycle i b l _ hi hb hl]
  ring

theorem divideCycle (c : (T.level (k+1)).cycles)
    (hc : ∀ i b y, j.map y ∈ T.U i → j.map y ∈ T.U b → c.val i b (j.map y) = 0) :
    ∃ z : (T.level k).cycles, ∀ i b x, x ∈ T.U i → x ∈ T.U b →
      c.val i b x = D.u i x * z.val i b x := by
  choose z hz he using fun i b => D.divide i (T.U i ∩ T.U b) Set.inter_subset_left
    ((T.opened _).inter (T.opened _)) _ (c.2.1 i b) (fun y hy => hc i b y hy.1 hy.2)
  refine ⟨⟨z,hz,?_⟩,fun i b x hi hb => he i b x ⟨hi,hb⟩⟩
  intro a b l x ha hb hl
  refine D.cancel (i := a) ha
    ((hz a b x ⟨ha,hb⟩).add (((T.level k).hol a b x ⟨ha,hb⟩).mul (hz b l x ⟨hb,hl⟩)))
    (hz a l x ⟨ha,hl⟩) ?_
  filter_upwards [(T.opened _).mem_nhds ha,(T.opened _).mem_nhds hb,
    (T.opened _).mem_nhds hl] with y ia ib il
  rw [mul_add,← he a b y ⟨ia,ib⟩,← he a l y ⟨ia,il⟩,← mul_assoc,
    ← D.shift k ia ib,mul_assoc,← he b l y ⟨ib,il⟩]
  exact c.2.2 _ _ _ _ ia ib il

theorem ker_pull (a : (T.level (k+1)).H1) (ha : (T.level (k+1)).pullH1 j a = 0) :
    a ∈ LinearMap.range (D.pushH1 k) := by
  obtain ⟨c,rfl⟩ := (T.level (k+1)).class_onto a
  rw [Line.pull_class] at ha
  obtain ⟨b,hb,h⟩ := (Line.zero_class _).mp ha
  choose s hs he using fun i => D.extend i (b i) (hb i)
  let t := coboundary (T.level (k+1)) s hs
  have hc : ∀ i l y, j.map y ∈ T.U i → j.map y ∈ T.U l →
      (c - t).val i l (j.map y) = 0 := by
    intro i l y hi hl
    change c.val i l (j.map y) - (s i _ - _ * s l _) = 0
    rw [he _ _ hi,he _ _ hl]
    exact sub_eq_zero.mpr (h _ _ _ hi hl)
  obtain ⟨z,hz⟩ := D.divideCycle (c - t) hc
  refine ⟨(T.level k).classOf z,?_⟩
  rw [D.push_class,eq_comm,← sub_eq_zero,← map_sub,Line.zero_class]
  refine ⟨s,hs,?_⟩
  intro i l x hi hl
  have e := hz i l x hi hl
  change c.val i l x - (s i x - _ * s l x) = _ at e
  change c.val i l x - D.u i x * z.val i l x = _
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))

structure Lift (k : ℕ) (r : ((T.level (k+1)).pull j).sections) (s : ι → M → ℂ)
    (c : (T.level k).cycles) : Prop where
  hol : ∀ i, Hol A (s i) (T.U i)
  value : ∀ i y, j.map y ∈ T.U i → s i (j.map y) = r.val i y
  diff : ∀ i b x, x ∈ T.U i → x ∈ T.U b →
    s i x - (T.level (k+1)).g i b x * s b x = D.u i x * c.val i b x

theorem exists_lift (r : ((T.level (k+1)).pull j).sections) : ∃ s c, D.Lift k r s c := by
  choose s hs hv using fun i => D.extend i (r.val i) (r.2.1 i)
  have hc : ∀ i b y, j.map y ∈ T.U i → j.map y ∈ T.U b →
      (coboundary (T.level (k+1)) s hs).val i b (j.map y) = 0 := by
    intro i b y hi hb
    change s i _ - _ * s b _ = 0
    rw [hv _ y hi,hv _ y hb]
    exact sub_eq_zero.mpr (r.2.2.2 _ _ _ hi hb)
  obtain ⟨c,he⟩ := D.divideCycle _ hc
  exact ⟨s,c,hs,hv,he⟩

theorem same_class {r : ((T.level (k+1)).pull j).sections} {s t : ι → M → ℂ}
    {c d : (T.level k).cycles} (h : D.Lift k r s c) (l : D.Lift k r t d) :
    (T.level k).classOf c = (T.level k).classOf d := by
  choose f hf he using fun i => D.divide i _ Set.Subset.rfl (T.opened i) _
    ((h.hol i).sub (l.hol i)) (fun y hy => by rw [Pi.sub_apply,h.value _ y hy,l.value _ y hy,sub_self])
  rw [← sub_eq_zero,← map_sub,Line.zero_class]
  refine ⟨f,hf,?_⟩
  intro i b x hi hb
  refine D.cancel (i := i) hi ((c - d).2.1 i b _ ⟨hi,hb⟩)
    ((hf i x hi).sub (((T.level k).hol i b _ ⟨hi,hb⟩).mul (hf b x hb))) ?_
  filter_upwards [(T.opened i).mem_nhds hi,(T.opened b).mem_nhds hb] with y ia ib
  change D.u i y * (c.val i b y - d.val i b y) = _
  rw [mul_sub,mul_sub,← h.diff _ _ _ ia ib,← l.diff _ _ _ ia ib,← he i y ia,
    ← mul_assoc,← D.shift k ia ib,mul_assoc,← he b y ib,Pi.sub_apply,Pi.sub_apply]
  ring

end Adapted

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
