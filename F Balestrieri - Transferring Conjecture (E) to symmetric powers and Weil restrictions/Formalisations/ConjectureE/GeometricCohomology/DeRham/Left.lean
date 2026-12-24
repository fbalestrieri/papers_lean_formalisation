import ConjectureE.GeometricCohomology.DeRham.Multiply

/-! # Exterior multiplication by a covector -/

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

theorem multiply_insert (α : E →L[ℝ] ℝ) (u : Alt E n) (v : Alt E m) :
    multiply E m (n+1) (insert α u) v = insert α (multiply E m n u v) := by
  induction n with
  | zero =>
    rw [multiply_succ,Nat.cast_zero,zero_add (1:ℝ),inv_one,one_smul]
    have he : ((multiply E m 0).flip v).comp (insert α u).curryLeft =
        α.smulRight (multiply E m 0 u v) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply,scalar_insert,map_smul]
      rfl
    rw [he]
    rfl
  | succ n ih =>
    let L := ((multiply E m n).flip v).comp u.curryLeft
    have he : ((multiply E m (n+1)).flip v).comp (insert α u).curryLeft =
        α.smulRight (multiply E m (n+1) u v) - (insertL α (m+n)).comp L := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply,curry_insert,map_sub,map_smul]
      exact congrArg (fun w => α x • multiply E m (n+1) u v - w) (ih (u.curryLeft x))
    erw [multiply_succ,he,map_sub (raise E (m+(n+1))),insert_anticommutes α L,sub_neg_eq_add]
    change ((↑(n+1) : ℝ)+1)⁻¹ • (insertL α _ (multiply E m (n+1) u v) +
      insertL α _ (raise E (m+n) L)) = _
    have comb (c : ℝ) (w : Alt E (m+n+1+1)) : c • w + w = (c+1) • w := by
      rw [add_smul,one_smul]
    unfold L
    erw [← factor u v,map_smul (insertL α (m+n+1)) ((n:ℝ)+1) (multiply E m (n+1) u v),
      Nat.cast_succ,add_comm (insertL α _ (multiply E m (n+1) u v)),comb,
      inv_smul_smul₀ (by positivity : ((n:ℝ)+1)+1 ≠ 0)]
    rfl

theorem insert_wedge_left (α : E →L[ℝ] ℝ) (u : Alt E n) (v : Alt E m)
    (h : n + m = k := by omega) :
    wedgeAt (k+1) (insert α u) v = insert α (wedgeAt k u v h) := by
  have e := (Nat.add_comm m n).trans h
  revert h
  subst k
  intro h
  exact multiply_insert α u v

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
