import ConjectureE.GeometricCohomology.DeRham.Natural
import ConjectureE.GeometricCohomology.DeRham.Leibniz

/-! # The exterior algebra of smooth forms and the Leibniz rule -/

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

open Metric
variable [FiniteDimensional ℝ E]

variable {k : ℕ}

theorem inChart_wedge (u : X → Alt E n) (v : X → Alt E m) (x : X) (h : n + m = k := by omega) :
    a.inChart (fun y => Alt.wedgeAt k (u y) (v y) h) x =
      fun z => Alt.wedgeAt k (a.inChart u x z) (a.inChart v x z) h :=
  funext fun _ => Alt.pull_wedge _ _ _ h

def wedgeAt (k : ℕ) (u : Form a U n) (v : Form a U m) (h : n+m=k := by omega) :
    Form a U k :=
  ⟨fun y => Alt.wedgeAt k (u.val y) (v.val y) h,by
    constructor
    · intro y hy
      dsimp only
      rw [Form.outside u y hy,Alt.wedge_zero_left]
    intro x z hz hu
    rw [inChart_wedge _ _ _ h]
    exact Alt.smooth_wedge (Form.smooth u x hz hu) (Form.smooth v x hz hu) h⟩

theorem wedgeAt_apply (u : Form a U n) (v : Form a U m) (x : X) (h : n + m = k := by omega) :
    (wedgeAt k u v h).val x = Alt.wedgeAt k (u.val x) (v.val x) h := rfl

theorem wedge_chart (u : Form a U n) (v : Form a U m) (x : X) (h : n + m = k := by omega) :
    a.inChart (wedgeAt k u v h).val x =
      fun z => Alt.wedgeAt k (a.inChart u.val x z) (a.inChart v.val x z) h :=
  inChart_wedge _ _ x h

def wedgeLinear (k : ℕ) (a : Atlas E X) (U : Opens X) (n m : ℕ) (h : n+m=k := by omega) :
    Form a U n →ₗ[ℝ] Form a U m →ₗ[ℝ] Form a U k where
  toFun u :=
    { toFun := fun v => wedgeAt k u v h
      map_add' := fun v w => Form.ext fun x _ =>
        Alt.wedge_add_right (u.val x) (v.val x) (w.val x) h
      map_smul' := fun c v => Form.ext fun x _ =>
        Alt.wedge_smul_right c (u.val x) (v.val x) h }
  map_add' u w := by
    apply LinearMap.ext
    intro v
    exact Form.ext fun x _ => Alt.wedge_add_left (u.val x) (w.val x) (v.val x) h
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    exact Form.ext fun x _ => Alt.wedge_smul_left c (u.val x) (v.val x) h

theorem wedge_comm (u : Form a U n) (v : Form a U m) (h : n+m=k := by omega) :
    wedgeAt k u v h = (-1:ℝ)^(n*m) • wedgeAt k v u :=
  Form.ext fun x _ => Alt.wedge_comm (u.val x) (v.val x) h

theorem wedge_assoc {p q l : ℕ} (u : Form a U n) (v : Form a U m) (w : Form a U k)
    (hp : n+m = p := by omega) (hq : m+k = q := by omega) (hl : n+m+k = l := by omega) :
    wedgeAt l (wedgeAt p u v hp) w = wedgeAt l u (wedgeAt q v w hq) :=
  Form.ext fun x _ => Alt.wedge_assoc (u.val x) (v.val x) (w.val x) hp hq hl

theorem d_wedge (u : Form a U n) (v : Form a U m) (h : n+m=k := by omega) :
    d a U k (wedgeAt k u v h) =
      wedgeAt (k+1) (d a U n u) v + (-1:ℝ)^n • wedgeAt (k+1) u (d a U m v) := by
  apply Form.ext
  intro x hx
  change _ = Alt.wedgeAt (k+1) ((d a U n u).val x) (v.val x) +
    (-1:ℝ)^n • Alt.wedgeAt (k+1) (u.val x) ((d a U m v).val x)
  rw [d_apply _ hx,d_apply _ hx,d_apply _ hx,wedge_chart _ _ _ h,
    Alt.ext_wedge ((Form.smoothAt u hx).differentiableAt (by simp))
      ((Form.smoothAt v hx).differentiableAt (by simp)) h,a.inChart_centre,a.inChart_centre]

end DeRham

end
end ConjectureE.GeometricCohomology
