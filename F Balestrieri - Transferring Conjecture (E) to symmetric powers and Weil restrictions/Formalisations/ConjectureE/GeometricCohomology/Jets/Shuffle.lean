import ConjectureE.GeometricCohomology.DeRham.Wedge
import ConjectureE.GeometricCohomology.DeRham.Curry

/-! # Shuffle expansions of wedge products in low degrees -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

namespace Shuffle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n m k : ℕ}

omit [FiniteDimensional ℝ E] in
theorem scalar_eq (u : Alt E 0) : (scalar E).symm u = u ![] := by
  obtain ⟨r,rfl⟩ := (scalar E).surjective u
  rw [(scalar E).symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem left (u : Alt E 0) (v : Alt E n) (t : Fin n → E) :
    Alt.wedgeAt n u v (by omega) t = u ![] * v t := by
  rw [Alt.wedge_scalar_left,scalar_eq]
  rfl

theorem right (u : Alt E n) (v : Alt E 0) (t : Fin n → E) :
    Alt.wedgeAt n u v (by omega) t = u t * v ![] := by
  rw [Alt.wedge_scalar_right,scalar_eq,mul_comm]
  rfl

theorem step (u : Alt E (n+1)) (v : Alt E (m+1)) (h : n+1+(m+1)=k+1)
    (x : E) (t : Fin k → E) :
    Alt.wedgeAt (k+1) u v h (Matrix.vecCons x t) =
      Alt.wedgeAt k (u.curryLeft x) v (by omega) t +
      (-1:ℝ)^(n+1) * Alt.wedgeAt k u (v.curryLeft x) (by omega) t := by
  change (Alt.wedgeAt (k+1) u v h).curryLeft x t = _
  rw [Alt.curry_wedge _ _ _ h]
  rfl

theorem wedge11 (u : Alt E 1) (v : Alt E 1) (a b : E) :
    Alt.wedgeAt 2 u v rfl ![a,b] =
      u ![a] * v ![b] + (-1:ℝ)^1 * (u ![b] * v ![a]) := by
  rw [step (n := 0) (m := 0) (k := 1) u v rfl,left,right]
  rfl

theorem wedge12 (u : Alt E 1) (v : Alt E 2) (a b c : E) :
    Alt.wedgeAt 3 u v rfl ![a,b,c] =
      u ![a] * v ![b,c] + (-1:ℝ)^1 * (u ![b] * v ![a,c] + (-1:ℝ)^1
      * (u ![c] * v ![a,b])) := by
  rw [step (n := 0) (m := 1) (k := 2) u v rfl,left,wedge11]
  rfl

theorem wedge21 (u : Alt E 2) (v : Alt E 1) (a b c : E) :
    Alt.wedgeAt 3 u v rfl ![a,b,c] =
      u ![a,b] * v ![c] + (-1:ℝ)^1 * (u ![a,c] * v ![b]) + (-1:ℝ)^2
      * (u ![b,c] * v ![a]) := by
  rw [step (n := 1) (m := 0) (k := 2) u v rfl,wedge11,right]
  rfl

theorem wedge13 (u : Alt E 1) (v : Alt E 3) (a b c d : E) :
    Alt.wedgeAt 4 u v rfl ![a,b,c,d] =
      u ![a] * v ![b,c,d] + (-1:ℝ)^1 * (u ![b] * v ![a,c,d] + (-1:ℝ)^1
      * (u ![c] * v ![a,b,d] + (-1:ℝ)^1 * (u ![d] * v ![a,b,c]))) := by
  rw [step (n := 0) (m := 2) (k := 3) u v rfl,left,wedge12]
  rfl

theorem wedge22 (u : Alt E 2) (v : Alt E 2) (a b c d : E) :
    Alt.wedgeAt 4 u v rfl ![a,b,c,d] =
      u ![a,b] * v ![c,d] + (-1:ℝ)^1 * (u ![a,c] * v ![b,d] + (-1:ℝ)^1
      * (u ![a,d] * v ![b,c])) + (-1:ℝ)^2 * (u ![b,c] * v ![a,d] + (-1:ℝ)^1
      * (u ![b,d] * v ![a,c]) + (-1:ℝ)^2 * (u ![c,d] * v ![a,b])) := by
  rw [step (n := 1) (m := 1) (k := 3) u v rfl,wedge12,wedge21]
  rfl

end Shuffle

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
