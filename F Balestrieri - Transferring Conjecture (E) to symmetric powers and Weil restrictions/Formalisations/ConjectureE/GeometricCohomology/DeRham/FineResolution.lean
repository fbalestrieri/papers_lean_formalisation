import ConjectureE.GeometricCohomology.DeRham.FineForms
import ConjectureE.GeometricCohomology.DeRham.Insert

/-! # The fine resolution furnished by differential forms -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

namespace Local

def constant (a : Atlas E X) : ℝ →ₗ[ℝ] Form a ⊤ 0 where
  toFun c := ⟨fun _ => scalar E c,fun _ h => False.elim (h True.intro),
    fun _ _ _ _ => contDiffAt_const (c := scalar E c)⟩
  map_add' c b := Form.ext fun _ _ => map_add (scalar E) c b
  map_smul' c b := Form.ext fun _ _ => map_smul (scalar E) c b

theorem d_constant (a : Atlas E X) (c : ℝ) : d a ⊤ 0 (constant a c) = 0 := by
  apply Form.ext
  intro x hx
  rw [d_apply _ hx]
  change Alt.raise E 0 (fderiv ℝ (Function.const E (scalar E c)) (a.centre x)) = 0
  rw [fderiv_const,Pi.zero_apply,map_zero]

theorem d_local (a : Atlas E X) (n : ℕ) :
    LocalMap (A := forms a n) (B := forms a (n+1)) (d a ⊤ n) := by
  intro x u hu
  have he := d_congr (u := u) (v := (0 : Form a ⊤ n)) (x := x)
    True.intro True.intro ((van_form _).mp hu)
  rw [map_zero] at he
  exact he

theorem closed_on (u : Form a ⊤ n) (hu : d a ⊤ n u ∈ (forms a (n+1)).van x) :
    ∃ V : Opens X, x ∈ V ∧ d a V n (res a le_top n u) = 0 := by
  obtain ⟨S,hS,oS,hx⟩ := eventually_nhds_iff.mp ((van_form _).mp hu)
  refine ⟨⟨S,oS⟩,hx,?_⟩
  rw [← res_d]
  exact Form.ext fun y hy => (res_apply _ _ hy).trans (hS y hy)

theorem constant_mono (a : Atlas E X) (x : X) (c : ℝ)
    (h : constant a c ∈ (forms a 0).van x) : c = 0 := by
  apply (scalar E).injective
  rw [map_zero]
  exact ((van_form _).mp h).self_of_nhds

theorem constant_initial (u : Form a ⊤ 0) (hu : d a ⊤ 0 u ∈ (forms a 1).van x) :
    ∃ c, At (A := forms a 0) x u (constant a c) := by
  obtain ⟨V,hv,h⟩ := closed_on u hu
  obtain ⟨W,hw,i,hc⟩ := locally_constant _ h hv
  refine ⟨value (res a (U := ⊤) (V := V) le_top 0 u) x,(at_form _ _).mpr ?_⟩
  filter_upwards [W.isOpen.eventually_mem hw] with y hy
  exact ((res_apply u le_top (i hy)).symm.trans (scalar_value _ y).symm).trans
    (congrArg (scalar E) (hc y hy))

variable [FiniteDimensional ℝ E] [T2Space X]

theorem lift_form (u : Form a ⊤ (n+1)) (hu : d a ⊤ (n+1) u ∈ (forms a (n+2)).van x) :
    ∃ v, At (A := forms a (n+1)) x u (d a ⊤ n v) := by
  obtain ⟨V,hv,h⟩ := closed_on u hu
  obtain ⟨W,hw,i,w,he⟩ := local_primitive _ h hv
  obtain ⟨v,hv'⟩ := global_germ w hw
  refine ⟨v,(at_form _ _).mpr ?_⟩
  have hd := d_congr (u := v) (v := w) (x := x) True.intro hw hv'
  rw [he,res_trans] at hd
  exact ((res_eventually u le_top hw).symm.trans hd.symm)

def smooth [CompactSpace X] (a : Atlas E X) : Resolution X where
  term := forms a
  d n := d a ⊤ n
  unit := constant a
  fine := forms_fine a
  pres := d_local a
  sq _ := d_d
  unit_closed := d_constant a
  mono := constant_mono a
  initial _ := constant_initial
  lift _ _ := lift_form

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
