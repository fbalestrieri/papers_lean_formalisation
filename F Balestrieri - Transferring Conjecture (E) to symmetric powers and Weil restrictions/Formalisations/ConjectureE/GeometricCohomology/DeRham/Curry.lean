import ConjectureE.GeometricCohomology.DeRham.Generators

/-! # The interior product is a graded derivation -/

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
variable {u v : Alt E n} {α β : E →L[ℝ] ℝ} {k : ℕ}

theorem insert_add (α : E →L[ℝ] ℝ) (u v : Alt E n) :
    insert α (u+v) = insert α u + insert α v :=
  map_add (insertL α n) u v

theorem curry_smul (c : ℝ) (u : Alt E (n+1)) (x : E) :
    (c • u).curryLeft x = c • u.curryLeft x := by
  let L : Alt E (n+1) →L[ℝ] E →L[ℝ] Alt E n := curryLeftLI.toContinuousLinearMap
  change L (c • u) x = _
  rw [map_smul]
  rfl

variable [FiniteDimensional ℝ E]

theorem curry_wedge (u : Alt E (n+1)) (v : Alt E (m+1)) (x : E)
    (h : n + 1 + (m+1) = k+1 := by omega) :
    (wedgeAt (k+1) u v h).curryLeft x =
      wedgeAt k (u.curryLeft x) v + (-1:ℝ)^(n+1) • wedgeAt k u (v.curryLeft x) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨β,a,rfl⟩ := decompose u
    obtain rfl : k = m+1 := by omega
    rw [wedge_sum_left,curry_sum,curry_sum,wedge_sum_left,wedge_sum_left,Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := m+1),curry_insert,scalar_insert,wedge_smul_left,
      insert_wedge_left _ _ _ (k := m),wedge_scalar_left,wedge_scalar_left,curry_smul,
      pow_one,neg_one_smul,sub_eq_add_neg]
  | succ n ih =>
    obtain ⟨β,a,rfl⟩ := decompose u
    obtain rfl : k = n+m+1+1 := by omega
    rw [wedge_sum_left,curry_sum,curry_sum,wedge_sum_left,wedge_sum_left,Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := n+m+1+1),curry_insert,curry_insert,wedge_sub_left,
      wedge_smul_left,ih (a i) (k := n+m+1) (by omega),insert_add,insert_smul,
      insert_wedge_left _ _ _ (k := n+m+1),insert_wedge_left _ _ _ (k := n+m+1),
      pow_succ (-1:ℝ) (n+1),mul_neg_one,neg_smul,← sub_eq_add_neg,sub_add_eq_sub_sub]

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
