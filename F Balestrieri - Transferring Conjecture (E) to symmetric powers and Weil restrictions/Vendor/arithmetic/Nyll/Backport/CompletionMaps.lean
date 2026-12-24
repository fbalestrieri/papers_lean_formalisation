/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2024 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion

@[expose] public section

noncomputable section

open WithAbs
variable {J K L : Type*} [Field J] [Field K] [Field L]
  [Algebra J K] [Algebra J L] [Algebra K L] [IsScalarTower J K L]
  (u : AbsoluteValue J ℝ) (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
  [v.LiesOver u] [w.LiesOver u] [w.LiesOver v]

theorem WithAbs.isometry_map : Isometry (WithAbs.map v w (algebraMap K L)) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  exact DFunLike.congr_fun (AbsoluteValue.LiesOver.comp_eq w v) x.ofAbs

namespace AbsoluteValue.Completion

def equiv : v.Completion ≃+* UniformSpace.Completion (WithAbs v) :=
  RingEquiv.refl _

def toCompletion {v : AbsoluteValue K ℝ} : v.Completion →+* UniformSpace.Completion (WithAbs v) :=
  RingHom.id _

def ofCompletion {v : AbsoluteValue K ℝ} : UniformSpace.Completion (WithAbs v) →+* v.Completion :=
  RingHom.id _

section
variable {v}
theorem equiv_apply (x : v.Completion) : equiv v x = toCompletion x := rfl
theorem equiv_symm_apply (x : UniformSpace.Completion (WithAbs v)) :
    (equiv v).symm x = ofCompletion x := rfl

theorem toCompletion_coe (x : WithAbs v) : toCompletion (x : v.Completion) = x := rfl
theorem ofCompletion_coe (x : WithAbs v) :
    ofCompletion (x : UniformSpace.Completion (WithAbs v)) = x := rfl
theorem norm_ofCompletion (x : UniformSpace.Completion (WithAbs v)) :
    ‖ofCompletion x‖ = ‖x‖ := rfl
theorem coe_zero : ((0 : WithAbs v) : v.Completion) = 0 := UniformSpace.Completion.coe_zero
theorem norm_coe (x : WithAbs v) : ‖(x : v.Completion)‖ = v x.ofAbs :=
  UniformSpace.Completion.norm_coe x
end

theorem isometry_toCompletion : Isometry (toCompletion (v := v)) := isometry_id
theorem isometry_ofCompletion : Isometry (ofCompletion (v := v)) := isometry_id
theorem continuous_toCompletion : Continuous (toCompletion (v := v)) :=
  (isometry_toCompletion v).continuous
theorem continuous_ofCompletion : Continuous (ofCompletion (v := v)) :=
  (isometry_ofCompletion v).continuous

theorem continuous_coe : Continuous ((↑) : WithAbs v → v.Completion) :=
  UniformSpace.Completion.continuous_coe _

theorem denseRange_coe : DenseRange ((↑) : WithAbs v → v.Completion) :=
  UniformSpace.Completion.denseRange_coe

variable {v} in
@[elab_as_elim]
theorem induction_on {p : v.Completion → Prop} (x : v.Completion) (hp : IsClosed {x | p x})
    (ih : ∀ a : WithAbs v, p a) : p x :=
  UniformSpace.Completion.induction_on (p := p) x hp ih

variable {v} in
theorem ext {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : v.Completion → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a : WithAbs v, f a = g a) : f = g :=
  (denseRange_coe v).equalizer hf hg (funext h)

theorem algebraMap_def {R : Type*} [CommSemiring R] [Algebra R (WithAbs v)]
    [UniformContinuousConstSMul R (WithAbs v)] (r : R) :
    algebraMap R v.Completion r = (algebraMap R (WithAbs v) r : v.Completion) := rfl

def map : v.Completion →+* w.Completion :=
  UniformSpace.Completion.mapRingHom (WithAbs.map v w (algebraMap K L)) (WithAbs.isometry_map v w).continuous

theorem isometry_map : Isometry (map v w) := (WithAbs.isometry_map v w).completion_map

theorem continuous_map : Continuous (map v w) := (isometry_map v w).continuous

@[simp]
theorem map_coe (x : WithAbs v) : map v w (x : v.Completion) = WithAbs.map v w (algebraMap K L) x :=
  UniformSpace.Completion.mapRingHom_coe (WithAbs.isometry_map v w).continuous x

@[simp]
theorem map_comp_map : (map v w).comp (map u v) = map u w :=
  DFunLike.ext' <| ext ((continuous_map v w).comp (continuous_map u v)) (continuous_map u w)
    (by simp [IsScalarTower.algebraMap_apply J K L])

@[simp]
theorem map_map (x : u.Completion) : map v w (map u v x) = map u w x :=
  congr($(map_comp_map u v w) x)

/-- If `w` lies over `v` with completions `K_v` and `L_w`, then there is a unique `K_v`-algebra
structure on `L_w` satisfying both `IsScalarTower K K_v L_w` and `ContinuousSMul K_v L_w`,
see `AbsoluteValue.Completion.algebraMap_eq_of_liesOver` and
`AbsoluteValue.Completion.algebra_eq_of_liesOver`. -/
@[instance_reducible]
noncomputable def algebraOfLiesOver : Algebra v.Completion w.Completion :=
  (map v w).toAlgebra

instance : letI := algebraOfLiesOver v w
    IsScalarTower K v.Completion w.Completion :=
  let := algebraOfLiesOver v w
  IsScalarTower.of_algebraMap_eq fun x ↦ (map_coe v w (toAbs v x)).symm

instance : letI := algebraOfLiesOver v w
    ContinuousSMul v.Completion w.Completion :=
  let := algebraOfLiesOver v w
  continuousSMul_of_algebraMap v.Completion w.Completion (continuous_map v w)

variable
  [Algebra u.Completion v.Completion] [IsScalarTower J u.Completion v.Completion]
  [Algebra u.Completion w.Completion] [IsScalarTower J u.Completion w.Completion]
  [Algebra v.Completion w.Completion] [IsScalarTower K v.Completion w.Completion]
  [ContinuousSMul u.Completion v.Completion]
  [ContinuousSMul u.Completion w.Completion]
  [ContinuousSMul v.Completion w.Completion]

theorem algebraMap_eq_of_liesOver : algebraMap v.Completion w.Completion = map v w :=
  DFunLike.ext' <| ext (continuous_algebraMap _ _) (continuous_map v w) fun x ↦
    (IsScalarTower.algebraMap_apply K v.Completion w.Completion x.ofAbs).symm.trans
      (map_coe v w x).symm

theorem algebraMap_apply_of_liesOver (x : v.Completion) :
    algebraMap v.Completion w.Completion x = map v w x := by
  rw [algebraMap_eq_of_liesOver]

end AbsoluteValue.Completion
