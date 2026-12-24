import ConjectureE.GeometricCohomology.SuspensionGenerator

/-! # The suspension generator on punctured three-space -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision

namespace Sphere
variable {K : Type} [CommRing K]

def coord (s : (Sing (space first)) _⦋0⦌) : ℝ :=
  (morph s default).val 0

def signValue (a : K) (s : (Sing (space first)) _⦋0⦌) :=
  if coord s < 0 then a else 0

theorem sign_edge (a : K) (s : (Sing (space first)) _⦋1⦌) :
    signValue a ((Sing (space first)).δ 0 s) =
      signValue a ((Sing (space first)).δ 1 s) := by
  let f : Domain 1 → ℝ := fun t => (morph s t).val 0
  have hc : Continuous f := (coord_continuous 0).comp
    (continuous_subtype_val.comp (morph s).hom.continuous)
  have he (u v : Domain 1) (hu : f u < 0) : f v < 0 := by
    by_contra! h
    obtain ⟨t,ht⟩ := intermediate_value_univ u v hc (show 0 ∈ Set.Icc (f u) (f v) from
      ⟨hu.le,h⟩)
    exact (show f t ≠ 0 from (morph s t).property) ht
  let p : Fin 2 → Domain 1 := fun i =>
    (SimplexCategory.toTop.map (SimplexCategory.δ i)) (default : Domain 0)
  have h : f (p 0) < 0 ↔ f (p 1) < 0 := ⟨he _ _,he _ _⟩
  change (if f (p 0) < 0 then a else 0) = (if f (p 1) < 0 then a else 0)
  simp only [h]

theorem sign_cycle (a : K) :
    ∃ r : SC (space first) K 0, deriv r = 0 ∧ r (ends positive negative) = a := by
  let r : SC (space first) K 0 := assign (Sing (space first)) (signValue a)
  have he (s : (Sing (space first)) _⦋0⦌) :
      r (simplex (Sing (space first)) s) = signValue a s :=
    assign_simplex _ _ _
  refine ⟨r,simplex_ext (P := Sing (space first)) ?_,?_⟩
  · intro s
    refine (d_simplex (Sing (space first)) r s).trans ?_
    rw [Fin.sum_univ_two]
    have h := (he _).trans ((sign_edge a s).trans (he _).symm)
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
      LinearMap.zero_apply,← sub_eq_add_neg,sub_eq_zero]
    exact h
  · rw [ends,map_sub,he,he,signValue,signValue]
    have hp : coord (vertex (X := space first) positive) = 1 := axis_same _ _
    have hn : coord (vertex (X := space first) negative) = -1 := axis_same _ _
    rw [hp,hn]
    norm_num

theorem axial_fundamental :
    ∃ z : cycles (chains (space axial)) 1, TwoEdges z ∧ Fundamental z := by
  haveI := axial_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := axial_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  let q := half_cover first_open 1
  obtain ⟨c,s,t,hs,ht⟩ := caps_arcs (incl q.k) (incl q.j) positive negative
  refine ⟨c.suspension q.comm,⟨image (incl q.i) s,image (incl q.f) t,?_⟩,
    fun K _ => ⟨q.square.arcs_detect q.comm components c K,?_⟩⟩
  · change send (incl q.i) c.left - send (incl q.f) c.right = _
    rw [hs,ht]
    exact congrArg₂ (· - ·)
      (simplex_map (TopCat.toSSet.map (incl q.i)) s)
      (simplex_map (TopCat.toSSet.map (incl q.f)) t)
  · intro a
    obtain ⟨r,hr,hz⟩ := sign_cycle a
    rw [← hz]
    exact q.square.suspension_hit q.comm (incl_emb _).injective c hr

theorem punctured_fundamental :
    ∃ z : cycles (chains (space punctured)) 2, Fundamental z := by
  haveI := punctured_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := punctured_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  obtain ⟨z,hz,hd⟩ := axial_fundamental
  let q := half_cover axial_open 2
  exact q.square.two_fundamental q.comm (incl_emb _).injective hz hd

end Sphere

end Node.Excision

end
end ConjectureE.GeometricCohomology
