import ConjectureE.GeometricCohomology.Restriction.AnalyticLift

/-! # The hyperplane connecting morphism -/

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

def obstruction (r : ((T.level (k+1)).pull j).sections) : (T.level k).H1 :=
  (T.level k).classOf (D.exists_lift r).choose_spec.choose

theorem obstruction_eq {r : ((T.level (k+1)).pull j).sections} {s : ι → M → ℂ}
    {c : (T.level k).cycles} (h : D.Lift k r s c) :
    D.obstruction r = (T.level k).classOf c :=
  D.same_class (D.exists_lift r).choose_spec.choose_spec h

def connect (k : ℕ) : ((T.level (k+1)).pull j).sections →ₗ[ℂ] (T.level k).H1 where
  toFun := D.obstruction
  map_add' r q := by
    obtain ⟨s,c,h⟩ := D.exists_lift r
    obtain ⟨t,d,l⟩ := D.exists_lift q
    rw [D.obstruction_eq h,D.obstruction_eq l,← map_add]
    refine D.obstruction_eq (s := s + t)
      ⟨fun i => (h.hol i).add (l.hol i),?_,?_⟩
    · intro i y hy
      simp only [Submodule.coe_add,Pi.add_apply,h.value _ y hy,l.value _ y hy]
    intro i b x hi hb
    simp only [Submodule.coe_add,Pi.add_apply,mul_add,← h.diff _ _ _ hi hb,← l.diff _ _ _ hi hb]
    ring
  map_smul' a r := by
    obtain ⟨s,c,h⟩ := D.exists_lift r
    rw [RingHom.id_apply,D.obstruction_eq h,← map_smul]
    refine D.obstruction_eq (s := a • s)
      ⟨fun i => (h.hol i).smul a,?_,?_⟩
    · intro i y hy
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,h.value _ y hy]
    intro i b x hi hb
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm (D.u i x),← h.diff _ _ _ hi hb]
    ring

theorem push_connect (r : ((T.level (k+1)).pull j).sections) :
    D.pushH1 k (D.connect k r) = 0 := by
  obtain ⟨s,c,h⟩ := D.exists_lift r
  change D.pushH1 k (D.obstruction r) = 0
  rw [D.obstruction_eq h,D.push_class,Line.zero_class]
  exact ⟨s,h.hol,fun i b x hi hb => (h.diff _ _ _ hi hb).symm⟩

theorem ker_connect (r : ((T.level (k+1)).pull j).sections) (hr : D.connect k r = 0) :
    r ∈ LinearMap.range ((T.level (k+1)).pullSection j) := by
  obtain ⟨s,c,h⟩ := D.exists_lift r
  change D.obstruction r = 0 at hr
  rw [D.obstruction_eq h,Line.zero_class] at hr
  obtain ⟨b,hb,he⟩ := hr
  let f (i : ι) (x : M) := s i x - D.u i x * b i x
  have hh (i : ι) : Hol A (f i) (T.U i) := (h.hol i).sub ((D.hol i).mul (hb i))
  have hg (i l x) (hi : x ∈ T.U i) (hl : x ∈ T.U l) :
      f i x = (T.level (k+1)).g i l x * f l x := by
    have e := h.diff i l x hi hl
    rw [he _ _ _ hi hl,mul_sub] at e
    dsimp [f]
    rw [mul_sub,← mul_assoc,D.shift k hi hl,mul_assoc]
    linear_combination e
  let t := (T.level (k+1)).makeSection f hh hg
  refine ⟨t,Line.section_ext fun i y hy => ?_⟩
  change t.val i (j.map y) = _
  rw [show t.val i (j.map y) = f i (j.map y) from Line.makeSection_apply (L := T.level (k+1))
    (h := hh) (he := hg) hy]
  simp only [f,h.value _ _ hy,D.vanish _ _ hy,zero_mul,sub_zero]

theorem pull_push (s : (T.level k).sections) :
    (T.level (k+1)).pullSection j (D.pushSection k s) = 0 := by
  refine Line.section_ext fun i y hy => ?_
  change D.u i (j.map y) * _ = 0
  rw [D.vanish _ _ hy,zero_mul]

end Adapted

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
