import ConjectureE.GeometricCohomology.Restriction.PrimitiveGluing
import Mathlib.Topology.Homotopy.Lifting

/-! # Cohomology on sheets over a contractible set -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {K : Type} [CommRing K] {n : ℕ} {X Y Z : TopCat.{0}}
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

def apex (n : ℕ) : Domain n := ULift.up (vertices n 0)

def pointSimplex (x : X) (n : ℕ) : (Sing X) _⦋n⦌ := ULift.up (constant (Domain n) x)

theorem discrete_simplex [DiscreteTopology X] (s : (Sing X) _⦋n⦌) :
    s = pointSimplex (morph s (apex _)) n := by
  apply ULift.ext
  apply TopCat.ext
  intro t
  exact (isPreconnected_range (morph s).hom.continuous).subsingleton
    (Set.mem_range_self t) (Set.mem_range_self (apex _))

theorem point_face (x : X) (i : Fin (n+2)) :
    (Sing X).δ i (pointSimplex x (n+1)) = pointSimplex x n := rfl

theorem point_deriv (u : SC X K n) (x : X) :
    deriv u (simplex (Sing X) (pointSimplex x (n+1))) =
      if Even n then 0 else u (simplex (Sing X) (pointSimplex x n)) := by
  refine (d_simplex (Sing X) u (pointSimplex x (n+1))).trans ?_
  simp only [point_face,← Finset.sum_smul,Fin.sum_neg_one_pow,
    show Even (n+2) ↔ Even n by rw [Nat.even_add]; simp]
  split <;> simp
  rfl

theorem discrete_zero (X : TopCat.{0}) [DiscreteTopology X] (K : Type) [CommRing K] (n : ℕ) :
    Subsingleton (Singular X K (n+1)) := by
  suffices ∀ z : Singular X K (n+1), z = 0 from ⟨fun z w => (this z).trans (this w).symm⟩
  intro z
  obtain ⟨u,rfl⟩ := (boundaries _ _ _).mkQ_surjective z
  by_cases hn : Even n
  · have hz : u = 0 := by
      apply Subtype.ext
      apply simplex_ext (P := Sing X)
      intro s
      rw [discrete_simplex s]
      have h := point_deriv u.val (morph s (apex _))
      rw [show deriv u.val = 0 from u.property,LinearMap.zero_apply,
        if_neg (show ¬Even (n+1) by simp [Nat.even_add_one,hn])] at h
      exact h.symm
    rw [hz,map_zero]
  apply (cls_zero u).mpr
  rw [Nat.add_sub_cancel]
  let v : SC X K n := assign (Sing X)
    (fun s => u.val (simplex (Sing X) (pointSimplex (morph s (apex _)) (n+1))))
  refine ⟨v,simplex_ext (P := Sing X) ?_⟩
  intro s
  rw [discrete_simplex s]
  exact (point_deriv v _).trans ((if_neg hn).trans (assign_simplex _ _ _))

theorem sheets {f : E → B} (h : IsCoveringMap f) [ContractibleSpace B]
    (K : Type) [CommRing K] (n : ℕ) :
    Subsingleton (Singular (TopCat.of E) K (n+1)) := by
  obtain ⟨b,⟨H⟩⟩ := id_nullhomotopic B
  let G : C(I × E,B) := ⟨fun z => H (z.1,f z.2),
    H.continuous.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))⟩
  have hg (x : E) : G (0,x) = f (ContinuousMap.id E x) := H.apply_zero (f x)
  let R := h.liftHomotopy G (ContinuousMap.id E) hg
  have he (x : E) : R (1,x) ∈ f ⁻¹' {b} :=
    (congrFun (h.liftHomotopy_lifts G (ContinuousMap.id E) hg) (1,x)).trans (H.apply_one (f x))
  let p : TopCat.of E ⟶ space (f ⁻¹' {b}) :=
    TopCat.ofHom ⟨fun x => ⟨R (1,x),he x⟩,
      (R.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let j : space (f ⁻¹' {b}) ⟶ TopCat.of E := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  have hr : TopCat.Homotopy (𝟙 (TopCat.of E)) (p ≫ j) :=
    ⟨R,h.liftHomotopy_zero G (ContinuousMap.id E) hg,fun _ => rfl⟩
  haveI := (h b).discreteTopology_fiber
  haveI := discrete_zero (space (f ⁻¹' {b})) K n
  have hz (x : Singular (TopCat.of E) K (n+1)) : x = 0 := by
    conv_lhs => rw [← restrict_id x,restrict_homotopy hr,restrict_comp,
      Subsingleton.elim (restrict j K (n+1) x) 0,map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem glue {S U V W : Set E} (q : Cover S U V W)
    (hu : Subsingleton (Singular (space U) K (n+1)))
    (hv : Subsingleton (Singular (space V) K (n+1)))
    (hw : Subsingleton (Singular (space W) K n)) :
    Subsingleton (Singular (space S) K (n+1)) := by
  suffices ∀ z : Singular (space S) K (n+1), z = 0 from
    ⟨fun z w => (this z).trans (this w).symm⟩
  intro z
  obtain ⟨u,rfl⟩ := (boundaries _ _ _).mkQ_surjective z
  have hd : deriv u.val = 0 := u.property
  obtain ⟨a,ha⟩ := exact_of_vanishing (C := chains (space U)) (cut_closed (incl q.i) hd)
  obtain ⟨b,hb⟩ := exact_of_vanishing (C := chains (space V)) (cut_closed (incl q.f) hd)
  apply (cls_zero u).mpr
  refine glue_primitives q hd ha hb ?_
  let y : cocycles (chains (space W)) K n := ⟨_,transition_closed q u.val ha hb⟩
  exact (cls_zero y).mp (Subsingleton.elim _ _)

theorem empty_zero [IsEmpty X] (K : Type) [CommRing K] (n : ℕ) :
    Subsingleton (Singular X K n) := by
  refine ⟨fun z w => ?_⟩
  obtain ⟨u,rfl⟩ := (boundaries _ _ _).mkQ_surjective z
  obtain ⟨v,rfl⟩ := (boundaries _ _ _).mkQ_surjective w
  exact congrArg _ (show u = v from Subtype.ext (simplex_ext (P := Sing X)
    (fun s => isEmptyElim (morph s (apex _)))))

end
end ConjectureE.ComparisonTheory.Curve
