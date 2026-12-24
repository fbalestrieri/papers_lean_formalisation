import ConjectureE.GeometricCohomology.TupleCone

/-! # Barycentric subdivision and its cochain homotopy on tuples -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

/-- A choice of centre on every nonempty tuple. Naturality, the
homotopy identity and shrinkage will be proved separately. -/
abbrev Centre (A : Type) := ∀ n : ℕ, Tuple A n → A

/-- Subdivide the faces and then cone them to the centre. -/
def sd (b : Centre A) (K : Type) [AddCommGroup K] (n : ℕ) :
    Form A K n →+ Form A K n :=
  match n with
  | 0 => AddMonoidHom.id _
  | n+1 =>
    { toFun := fun u v => d A K n (sd b K n (cone (b _ v) K n u)) v
      map_zero' := by ext v; simp
      map_add' := by intros; ext v; simp }

theorem sd_succ (b : Centre A) (u : Form A K (n+1)) (v : Tuple A (n+1)) :
    sd b K (n+1) u v = d A K n (sd b K n (cone (b _ v) K n u)) v := rfl

theorem cone_d_zero (a : A) (u : Form A K 0) :
    d A K 0 (cone a K 0 (d A K 0 u)) = d A K 0 u := by
  ext v
  have he (w : Tuple A 0) :
      cone a K 0 (d A K 0 u) w = u w - u (fun _ => a) := by
    change d A K 0 u (prepend a w) = _
    rw [d_zero,face_zero]
    have hx : face (prepend a w) 1 = fun _ => a := by ext i; fin_cases i; rfl
    rw [hx]
  rw [d_zero,d_zero,he,he,sub_sub_sub_cancel_right]

theorem sd_d (b : Centre A) (u : Form A K n) :
    sd b K (n+1) (d A K n u) = d A K n (sd b K n u) := by
  induction n with
  | zero =>
    ext v
    exact congrFun (cone_d_zero (b _ v) u) v
  | succ n ih =>
    ext v
    rw [sd_succ,cone_d,map_sub,ih,map_sub,d_d,sub_zero]

/-- Cone the discrepancy between the subdivided and original chain,
correcting by the homotopy on the faces. -/
def prism (b : Centre A) (K : Type) [AddCommGroup K] (n : ℕ) :
    Form A K (n+1) →+ Form A K n :=
  match n with
  | 0 => 0
  | n+1 =>
    { toFun := fun u v => (sd b K (n+1) (cone (b _ v) K (n+1) u) -
        cone (b _ v) K (n+1) u - d A K n (prism b K n (cone (b _ v) K (n+1) u))) v
      map_zero' := by ext v; simp
      map_add' := by intros; ext v; simp; abel }

theorem prism_succ (b : Centre A) (u : Form A K (n+2)) (v : Tuple A (n+1)) :
    prism b K (n+1) u v = (sd b K (n+1) (cone (b _ v) K (n+1) u) -
       cone (b _ v) K (n+1) u - d A K n (prism b K n (cone (b _ v) K (n+1) u))) v := rfl

theorem prism_d (b : Centre A) (u : Form A K (n+1)) :
    prism b K (n+1) (d A K (n+1) u) =
      sd b K (n+1) u - u - d A K n (prism b K n u) := by
  induction n with
  | zero =>
    ext v
    rw [prism_succ,cone_d,map_sub,sd_d]
    change (sd b K 1 u - d A K 0 _ - (u - d A K 0 _) - d A K 0 (0 : Form A K 0)) v =
      (sd b K 1 u - u - d A K 0 (0 : Form A K 0)) v
    simp [sd]
  | succ n ih =>
    ext v
    rw [prism_succ,cone_d,map_sub,sd_d,map_sub,ih,map_sub,map_sub,map_sub,d_d]
    simp only [Pi.sub_apply,Pi.zero_apply]
    abel

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
