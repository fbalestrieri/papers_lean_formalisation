import ConjectureE.GeometricCohomology.DeRham.GlobalGerm

/-! # Fine terms of the de Rham complex -/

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

def forms (a : Atlas E X) (n : ℕ) : Term X where
  carrier := Form a ⊤ n
  van x :=
    { carrier := {u | u.val =ᶠ[𝓝 x] 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro u v hu hv
        exact (hu.add hv).trans (by rw [add_zero])
      smul_mem' := by
        intro c u hu
        exact (hu.const_smul c).trans (by rw [smul_zero]) }
  near := fun {_} {_} h => eventually_eventually_nhds.mpr h

theorem van_form (u : Form a ⊤ n) :
    u ∈ (forms a n).van x ↔ u.val =ᶠ[𝓝 x] 0 := Iff.rfl

theorem at_form (u v : Form a ⊤ n) :
    At (A := forms a n) x u v ↔ u.val =ᶠ[𝓝 x] v.val := by
  change (∀ᶠ y in 𝓝 x, u.val y - v.val y = 0) ↔ _
  exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero)

theorem zero_form (u : Form a ⊤ n) : Zero (A := forms a n) u ↔ u = 0 := by
  refine ⟨fun h => Form.ext fun x _ => ((van_form u).mp (h x)).self_of_nhds,?_⟩
  rintro rfl x
  exact Submodule.zero_mem _

def mult {f : X → ℝ} (hf : SmoothScalar a f) (n : ℕ) :
    forms a n →ₗ[ℝ] forms a n where
  toFun := fun (u : Form a ⊤ n) => ⟨_,hf.act u⟩
  map_add' _ _ := Form.ext fun x _ => smul_add (f x) _ _
  map_smul' c _ := Form.ext fun x _ => smul_comm (f x) c _

theorem mult_local {f : X → ℝ} (hf : SmoothScalar a f) (n : ℕ) : LocalMap (mult hf n) := by
  intro x u hu
  apply (van_form _).mpr
  filter_upwards [(van_form _).mp hu] with y hy
  exact (congrArg (fun w : Alt E n => f y • w) hy).trans (smul_zero _)

theorem mult_vanish {f : X → ℝ} (hf : SmoothScalar a f) (n : ℕ) (h : x ∉ tsupport f) :
    ∀ᶠ y in 𝓝 x, ∀ v, mult hf n v ∈ (forms a n).van y := by
  filter_upwards [eventually_eventually_nhds.mpr (notMem_tsupport_iff_eventuallyEq.mp h)]
    with y hy
  intro u
  apply (van_form _).mpr
  filter_upwards [hy] with z hz
  change f z • _ = 0
  rw [hz,Pi.zero_apply,zero_smul]

theorem forms_fine [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E]
    (a : Atlas E X) (n : ℕ) : Fine (forms a n) := by
  classical
  intro U hu
  obtain ⟨b,hb⟩ := partition a U hu
  let p := fun i => if i ∈ b.indices then mult (b.smooth i) n else 0
  refine ⟨b.indices,p,?_,?_,fun i hi => if_neg hi,?_⟩
  · intro i
    unfold p
    split
    · exact mult_local _ _
    exact fun _ _ _ => Submodule.zero_mem _
  · intro i x hx
    unfold p
    split
    · exact mult_vanish _ _ (mt (fun h => hb i h) hx)
    exact Eventually.of_forall fun _ _ => Submodule.zero_mem _
  · intro u
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (part_sum b u)
    exact DFunLike.congr_fun (if_pos hi : p i = mult (b.smooth i) n) u

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
