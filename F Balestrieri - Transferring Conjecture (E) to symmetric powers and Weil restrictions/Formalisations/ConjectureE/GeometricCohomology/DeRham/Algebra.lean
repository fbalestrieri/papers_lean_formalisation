import ConjectureE.GeometricCohomology.DeRham.Generators

/-! # Graded commutativity of the exterior algebra -/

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

variable [FiniteDimensional ℝ E]

theorem insert_wedge_right (u : Alt E n) (α : E →L[ℝ] ℝ) (v : Alt E m)
    (h : n + m = k := by omega) :
    wedgeAt (k+1) u (insert α v) = (-1:ℝ)^n • insert α (wedgeAt k u v h) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [pow_zero,one_smul,wedge_scalar_left,wedge_scalar_left,insert_smul]
  | succ n ih =>
    obtain ⟨β,w,rfl⟩ := decompose u
    obtain rfl : k = n+m+1 := by omega
    rw [wedge_sum_left,wedge_sum_left,insert_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := n+m+1),ih (w i) (k := n+m) rfl,insert_smul,
      insert_wedge_left _ _ _ (k := n+m),insert_swap,pow_succ,mul_neg_one,
      neg_smul,smul_neg]

theorem wedge_scalar_right (u : Alt E n) (v : Alt E 0) :
    wedgeAt n u v = (scalar E).symm v • u := by
  induction n with
  | zero =>
    rw [wedge_scalar_left]
    apply (scalar E).symm.injective
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | succ n ih =>
    obtain ⟨β,w,rfl⟩ := decompose u
    rw [wedge_sum_left,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := n),ih,insert_smul]

theorem wedge_comm (u : Alt E n) (v : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k u v h = (-1:ℝ)^(n*m) • wedgeAt k v u := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [Nat.zero_mul,pow_zero,one_smul,wedge_scalar_left,wedge_scalar_right]
  | succ n ih =>
    obtain ⟨β,w,rfl⟩ := decompose u
    obtain rfl : k = n+m+1 := by omega
    rw [wedge_sum_left,wedge_sum_right,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := n+m),ih (w i) (k := n+m) rfl,insert_smul,
      insert_wedge_right _ _ _ (k := n+m),smul_smul,Nat.succ_mul,pow_add,mul_assoc,
      ← mul_pow,neg_one_mul,neg_neg,one_pow,mul_one]

theorem wedge_assoc {p q l : ℕ} (u : Alt E n) (v : Alt E m) (w : Alt E k)
    (hp : n+m = p := by omega) (hq : m+k = q := by omega)
    (hl : n+m+k = l := by omega) :
    wedgeAt l (wedgeAt p u v hp) w = wedgeAt l u (wedgeAt q v w hq) := by
  induction n generalizing p l with
  | zero =>
    obtain rfl : p = m := by omega
    obtain rfl : l = p+k := by omega
    subst q
    rw [wedge_scalar_left,wedge_scalar_left,wedge_smul_left]
  | succ n ih =>
    obtain ⟨β,a,rfl⟩ := decompose u
    obtain rfl : p = n+m+1 := by omega
    obtain rfl : l = n+m+k+1 := by omega
    rw [wedge_sum_left,wedge_sum_left,wedge_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := n+m),insert_wedge_left _ _ _ (k := n+m+k),
      ih (a i) (p := n+m) (l := n+m+k) rfl rfl,insert_wedge_left _ _ _ (k := n+m+k)]

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
