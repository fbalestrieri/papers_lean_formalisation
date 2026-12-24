import ConjectureE.GeometricCohomology.TupleSubdivision

/-! # Naturality under maps preserving the chosen centres -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

def Preserves (b : Centre A) (c : Centre B) (f : A → B) : Prop :=
  ∀ n (v : Tuple A n), f (b n v) = c n (f ∘ v)

def pre (f : A → B) (K : Type) [AddCommGroup K] (n : ℕ) :
    Form B K n →+ Form A K n where
  toFun u v := u (f ∘ v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pre_apply (f : A → B) (u : Form B K n) (v : Tuple A n) :
    pre f K n u v = u (f ∘ v) := rfl

theorem cone_pre (f : A → B) (a : A) (u : Form B K (n+1)) :
    cone a K n (pre f K (n+1) u) = pre f K n (cone (f a) K n u) := by
  ext v
  change u (f ∘ prepend a v) = u (prepend (f a) (f ∘ v))
  apply congrArg u
  ext i
  cases i using Fin.cases <;> simp [prepend]

theorem d_pre (f : A → B) (u : Form B K n) :
    d A K n (pre f K n u) = pre f K (n+1) (d B K n u) := rfl

theorem Preserves.sd_pre {f : A → B} (hf : Preserves b c f) (u : Form B K n) :
    sd b K n (pre f K n u) = pre f K n (sd c K n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext v
    rw [pre_apply,sd_succ,sd_succ,cone_pre,hf,ih,d_pre,pre_apply]

theorem Preserves.prism_pre {f : A → B} (hf : Preserves b c f) (u : Form B K (n+1)) :
    prism b K n (pre f K (n+1) u) = pre f K n (prism c K n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext v
    rw [pre_apply,prism_succ,prism_succ,cone_pre,hf,hf.sd_pre,ih,d_pre]
    rfl

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
