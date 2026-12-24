import ConjectureE.GeometricCohomology.SmallSimplex

/-! # Acyclicity of singular cochains vanishing on small simplices -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [CommRing K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

open Metric Filter
open scoped Topology
variable {r : ℝ} {m k : ℕ}

open Cohomology
variable {X Y : TopCat.{0}}

variable {𝒰 : Set (Set X)}

def approx (u : SC X K (n+1)) (k : ℕ) : SC X K n :=
  ∑ i ∈ Finset.range k, -homotopy (subdivide^[i] u)

theorem approx_succ (u : SC X K (n+1)) (k : ℕ) :
    approx u (k+1) = approx u k - homotopy (subdivide^[k] u) := by
  rw [approx,Finset.sum_range_succ,← approx,sub_eq_add_neg]

theorem subdivide_zero : subdivide (0 : SC X K n) = 0 := by
  apply form_ext
  intro σ
  rw [form_subdivide,map_zero,map_zero]

theorem homotopy_zero : homotopy (0 : SC X K (n+1)) = 0 := by
  apply form_ext
  intro σ
  rw [form_homotopy,map_zero,map_zero,map_zero]

theorem cycle_iterate {u : SC X K n} (h : deriv u = 0) (k : ℕ) :
    deriv (subdivide^[k] u) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply',deriv_subdivide,ih,subdivide_zero]

theorem deriv_approx {u : SC X K (n+1)} (h : deriv u = 0) (k : ℕ) :
    deriv (approx u k) = u - subdivide^[k] u := by
  induction k with
  | zero => simp [approx,deriv]
  | succ k ih =>
    rw [approx_succ,show ∀ x y : SC X K n, deriv (x-y) = deriv x - deriv y
      from fun x y => map_sub _ x y,ih,deriv_homotopy,cycle_iterate h,homotopy_zero,
      Function.iterate_succ_apply']
    abel

theorem Negligible.approx_zero {u : SC X K (n+1)} (hu : Negligible 𝒰 u) (k : ℕ) :
    Negligible 𝒰 (approx u k) := by
  intro σ h
  rw [approx,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.neg_apply,(hu.iterations i).prism σ h,neg_zero]

theorem Negligible.stabilizes {u : SC X K (n+1)}
    (hu : Negligible 𝒰 u) (h : Covers 𝒰) (σ : (Sing X) _⦋n⦌) :
    ∃ a : K, ∀ᶠ k : ℕ in atTop, approx u k (simplex (Sing X) σ) = a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventual h σ)
  refine ⟨approx u N (simplex (Sing X) σ),eventually_atTop.mpr ⟨N,?_⟩⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [approx_succ,LinearMap.sub_apply,ih,homotopy_apply,hN k hk,map_zero]
    exact sub_zero _

/-- A cocycle zero on every small simplex is the coboundary of a
cochain with the same vanishing. The primitive is the eventual
value of the finite prism sums, evaluated on each simplex. -/
theorem Negligible.exact {u : SC X K (n+1)} (hu : Negligible 𝒰 u)
    (h : Covers 𝒰) (hd : deriv u = 0) :
    ∃ v : SC X K n, Negligible 𝒰 v ∧ deriv v = u := by
  choose a ha using hu.stabilizes h
  let v : SC X K n := assign (Sing X) a
  have he (σ : (Sing X) _⦋n⦌) : ∀ᶠ k : ℕ in atTop,
      approx u k (simplex (Sing X) σ) = v (simplex (Sing X) σ) :=
    (ha σ).mono (fun _ hk => hk.trans (assign_simplex _ a σ).symm)
  refine ⟨v,?_,simplex_ext (P := Sing X) ?_⟩
  · intro σ hσ
    obtain ⟨k,hk⟩ := (he σ).exists
    exact hk.symm.trans (hu.approx_zero k σ hσ)
  · intro σ
    have hf : ∀ᶠ k : ℕ in atTop, ∀ i : Fin (n+2),
        approx u k (simplex (Sing X) ((Sing X).δ i σ)) =
          v (simplex (Sing X) ((Sing X).δ i σ)) :=
      eventually_all.mpr (fun i => he _)
    obtain ⟨k,hk,hz⟩ := (hf.and (hu.eventual h σ)).exists
    have heq : deriv (approx u k) (simplex (Sing X) σ) = deriv v (simplex (Sing X) σ) := by
      refine (d_simplex (Sing X) (approx u k) σ).trans
        (Eq.trans ?_ (d_simplex (Sing X) v σ).symm)
      exact Finset.sum_congr rfl fun i _ => congrArg (((-1 : ℤ)^i.val) • ·) (hk i)
    refine heq.symm.trans ?_
    rw [deriv_approx hd,LinearMap.sub_apply]
    have hv := form_value σ (subdivide^[k] u)
    rw [hz] at hv
    exact sub_eq_self.mpr hv.symm

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
