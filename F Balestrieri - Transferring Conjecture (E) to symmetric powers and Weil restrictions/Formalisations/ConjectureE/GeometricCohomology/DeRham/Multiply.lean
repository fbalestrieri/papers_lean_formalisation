import ConjectureE.GeometricCohomology.DeRham.Insert

/-! # The normalized exterior product of alternating forms -/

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

set_option synthInstance.maxSize 512

def through {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : E →L[ℝ] F) (d : G →L[ℝ] H) :
    (F →L[ℝ] G) →L[ℝ] E →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ E G H d).comp (c.precomp G)

def step (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n k : ℕ) :
    (Alt E n →L[ℝ] Alt E k) →L[ℝ] Alt E (n+1) →L[ℝ] Alt E (k+1) :=
  let c : Alt E (n+1) →L[ℝ] E →L[ℝ] Alt E n :=
    curryLeftLI.toContinuousLinearMap
  let j := ContinuousLinearMap.compL ℝ E (Alt E n) (Alt E k)
  (through (E := Alt E (n+1)) (F := E →L[ℝ] Alt E n) (G := E →L[ℝ] Alt E k)
    (H := Alt E (k+1)) c (raise E k)).comp j

/-- Left-recursive exterior multiplication. Dividing by the number of
choices of the first factor's leading slot gives the shuffle convention. -/
def multiply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    (n : ℕ) → Alt E n →L[ℝ] Alt E m →L[ℝ] Alt E (m+n)
  | 0 => (ContinuousLinearMap.lsmul ℝ ℝ).comp
      (scalar E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | n+1 => ((n : ℝ)+1)⁻¹ • ((step E n (m+n)).comp (multiply E m n).flip).flip

theorem multiply_succ (u : Alt E (n+1)) (v : Alt E m) :
    multiply E m (n+1) u v = ((n : ℝ)+1)⁻¹ •
      raise E (m+n) (((multiply E m n).flip v).comp u.curryLeft) := rfl

theorem factor (u : Alt E (n+1)) (v : Alt E m) :
    ((n : ℝ)+1) • multiply E m (n+1) u v =
      raise E (m+n) (((multiply E m n).flip v).comp u.curryLeft) := by
  rw [multiply_succ,smul_inv_smul₀ (by positivity : (n : ℝ)+1 ≠ 0)]

def shift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
    (h : n = k) : Alt E n ≃L[ℝ] Alt E k :=
  h ▸ ContinuousLinearEquiv.refl ℝ (Alt E n)

def wedgeMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n m k : ℕ) (h : n + m = k := by omega) :
    Alt E n →L[ℝ] Alt E m →L[ℝ] Alt E k :=
  (ContinuousLinearMap.compL ℝ _ _ _
    (shift E ((Nat.add_comm m n).trans h)).toContinuousLinearMap).comp (multiply E m n)

abbrev wedgeAt (k : ℕ) (u : Alt E n) (v : Alt E m) (h : n + m = k := by omega) :=
  wedgeMap E n m k h u v

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
