import ConjectureE.GeometricCohomology.DeRham.Constants

/-! # Exterior multiplication by a one-form -/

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

namespace Alt

open ContinuousAlternatingMap
variable [FiniteDimensional ℝ E]
    {u v : Alt E n} {α β : E →L[ℝ] ℝ} {k : ℕ}

abbrev raise (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    (E →L[ℝ] Alt E n) →L[ℝ] Alt E (n+1) :=
  alternatizeUncurryFinCLM ℝ E ℝ

abbrev insertL (α : E →L[ℝ] ℝ) (n : ℕ) : Alt E n →L[ℝ] Alt E (n+1) :=
  (raise E n).comp (ContinuousLinearMap.smulRightL ℝ E (Alt E n) α)

abbrev insert (α : E →L[ℝ] ℝ) (u : Alt E n) := insertL α n u

omit [FiniteDimensional ℝ E] in
theorem insert_apply (α : E →L[ℝ] ℝ) (u : Alt E n) (v : Fin (n+1) → E) :
    insert α u v =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val • (α (v i) * u (i.removeNth v)) :=
  alternatizeUncurryFin_apply (α.smulRight u) v

omit [FiniteDimensional ℝ E] in
theorem curry_insert (α : E →L[ℝ] ℝ) (u : Alt E (n+1)) (v : E) :
    (insert α u).curryLeft v = α v • u - insert α (u.curryLeft v) := by
  ext t
  change insert α u (Fin.cons v t : Fin (n+2) → E) = α v * u t - insert α (u.curryLeft v) t
  rw [insert_apply,Fin.sum_univ_succ,insert_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp [Fin.removeNth_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tube.remove_contract,Fin.cons_succ,Fin.val_succ,pow_succ,← smul_smul,
    neg_smul,one_smul,smul_neg]
  rfl

omit [FiniteDimensional ℝ E] in
theorem scalar_insert (α : E →L[ℝ] ℝ) (u : Alt E 0) (v : E) :
    (insert α u).curryLeft v = α v • u := by
  ext t
  change insert α u (Fin.cons v t : Fin 1 → E) = α v * u t
  rw [insert_apply]
  simp [Fin.removeNth_zero]

omit [FiniteDimensional ℝ E] in
theorem insert_anticommutes (α : E →L[ℝ] ℝ) (L : E →L[ℝ] Alt E n) :
    raise E (n+1) ((insertL α n).comp L) = - insert α (raise E n L) := by
  let A := (ContinuousLinearMap.smulRightL ℝ E (Alt E n) α).comp L + α.smulRight L
  have ha (x y : E) : A x y = A y x := add_comm _ _
  have he := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric ha
  have H : (raise E n).comp A =
      (insertL α n).comp L + α.smulRight (raise E n L) := by
    apply ContinuousLinearMap.ext
    intro x
    change raise E n (α.smulRight (L x) + α x • L) = _
    rw [map_add,map_smul]
    rfl
  change raise E (n+1) ((raise E n).comp A) = 0 at he
  rw [H,map_add] at he
  exact eq_neg_of_add_eq_zero_left he

omit [FiniteDimensional ℝ E] in
theorem insert_swap (α β : E →L[ℝ] ℝ) (u : Alt E n) :
    insert α (insert β u) = - insert β (insert α u) := by
  have h : (insertL β n).comp (α.smulRight u) = α.smulRight (insert β u) := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul (insertL β n) (α x) u
  have he := insert_anticommutes β (α.smulRight u)
  rw [h] at he
  exact he

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
