import ConjectureE.ComparisonTheory.CurveVertical

/-! # Subtracting the section and fibrewise primitive -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

theorem vanish_sub {a b : SC Y K n} {S : Set Y} (ha : Vanishes a S) (hb : Vanishes b S) :
    Vanishes (a-b) S := by
  unfold Vanishes at *
  rw [map_sub,ha,hb,sub_zero]

theorem vanish_pull {u : SC X K n} {S : Set X} (hu : Vanishes u S)
    (g : Y ⟶ X) {T : Set Y} (i : ∀ z ∈ T, g z ∈ S) : Vanishes (cut g K n u) T := by
  apply (vanishes_iff _ _).mpr
  intro σ hσ
  exact (cut_apply _ _ _).trans ((vanishes_iff _ _).mp hu _
    (fun t => i _ (hσ t)))

def away (q : Y ⟶ C) (s : C ⟶ Y) (K : Type) [CommRing K] (n : ℕ) :
    SC Y K n →ₗ[K] SC Y K n := LinearMap.id - cut (q ≫ s) K n

theorem away_apply (q : Y ⟶ C) (s : C ⟶ Y) (u : SC Y K n) :
    away q s K n u = u - cut (q ≫ s) K n u := rfl

theorem away_deriv (q : Y ⟶ C) (s : C ⟶ Y) (u : SC Y K n) :
    deriv (away q s K n u) = away q s K (n+1) (deriv u) := by
  rw [away_apply,away_apply,deriv_sub,cut_deriv]

theorem vanish_away (hs : s ≫ q = 𝟙 C) {u : SC Y K n}
    (hu : Vanishes u (q ⁻¹' P)) : Vanishes (away q s K n u) (q ⁻¹' P) := by
  refine vanish_sub hu (vanish_pull hu _ ?_)
  intro z hz
  change q (s (q z)) ∈ P
  rw [show q (s (q z)) = q z from congrArg (fun m : C ⟶ C => m (q z)) hs]
  exact hz

variable (q s) (A : SC Y K 1 →ₗ[K] SC Y K 0)

def adjust (u : SC Y K 1) := away q s K 1 u - deriv (A u)

theorem adjust_sub (u v : SC Y K 1) :
    adjust q s A (u-v) = adjust q s A u - adjust q s A v := by
  rw [adjust,adjust,adjust,map_sub,map_sub,deriv_sub]
  abel

theorem adjust_deriv (u : SC Y K 1) :
    deriv (adjust q s A u) = away q s K 2 (deriv u) := by
  rw [adjust,deriv_sub,away_deriv,show deriv (deriv (A u)) = 0 from d_d _ _ _,sub_zero]

variable {q s A}

structure Vertical (q : Y ⟶ C) (s : C ⟶ Y) (A : SC Y K 1 →ₗ[K] SC Y K 0) : Prop where
  d : ∀ v, A (deriv v) = away q s K 0 v
  res : ∀ P : Set C, ∀ u, Vanishes u (q ⁻¹' P) → Vanishes (A u) (q ⁻¹' P)

theorem Vertical.exact (hA : Vertical q s A) (hs : s ≫ q = 𝟙 C)
    {u : SC Y K 1} {v : SC Y K 0} (hu : Vanishes (u - deriv v) (q ⁻¹' P)) :
    Vanishes (adjust q s A u) (q ⁻¹' P) := by
  have H := vanish_sub (vanish_away hs hu) (hA.res _ _ hu).deriv
  have e : adjust q s A (deriv v) = 0 := by
    rw [adjust,hA.d,away_deriv,sub_self]
  change Vanishes (adjust q s A (u - deriv v)) _ at H
  rwa [adjust_sub,e,sub_zero] at H

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
