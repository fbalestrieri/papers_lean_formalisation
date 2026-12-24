import ConjectureE.GeometricCohomology.DeRham.Parametric

/-! # Splitting the form differential along an interval -/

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

open Set MeasureTheory Metric
namespace Tube

variable [FiniteDimensional ℝ E] {S : Set E} {t : ℝ} {w : ℝ × E → F}

open ContinuousAlternatingMap

abbrev horizontal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] ℝ × E :=
  .inr ℝ ℝ E

abbrev unit (E : Type) [NormedAddCommGroup E] : ℝ × E := (1,0)

def trace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Alt (ℝ × E) n →L[ℝ] Alt E n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => v.compContinuousLinearMap (horizontal E)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def contract (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Alt (ℝ × E) (n+1) →L[ℝ] Alt E n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => trace E n (v.curryLeft (unit E))
    map_add' := by intro x y;rw [curryLeft_add];rfl
    map_smul' := by intro c x;rw [curryLeft_smul];rfl }

theorem contract_apply (v : Alt (ℝ × E) (n+1)) (u : Fin n → E) :
    contract E n v u = v (Fin.cons (unit E) (⇑(horizontal E) ∘ u)) := rfl

theorem remove_contract {T : Type} (x : T) (v : Fin (n+1) → T) (i : Fin (n+1)) :
    i.succ.removeNth (Fin.cons x v : Fin (n+2) → T) =
      (Fin.cons x (i.removeNth v) : Fin (n+1) → T) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [Fin.removeNth]
  simp [Fin.removeNth]

theorem split (L : (ℝ × E) →L[ℝ] Alt (ℝ × E) (n+1)) :
    contract E (n+1) (alternatizeUncurryFin L) =
      trace E (n+1) (L (unit E)) -
        alternatizeUncurryFin ((contract E n).comp (L.comp (horizontal E))) := by
  ext u
  rw [contract_apply,alternatizeUncurryFin_apply,Fin.sum_univ_succ,
    sub_apply,alternatizeUncurryFin_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp [Fin.removeNth_zero]
    rfl
  apply Finset.sum_congr rfl
  intro i _
  rw [remove_contract,Fin.cons_succ,Fin.val_succ,pow_succ,← smul_smul,
    neg_smul,one_smul,smul_neg]
  rfl

end Tube
end DeRham

end
end ConjectureE.GeometricCohomology
