import Mathlib.Topology.LocallyConstant.Basic
import ConjectureE.GeometricCohomology.Restriction.ManifoldAtlas

/-! # Compatible chart potentials on small singular simplices -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

variable {G : Type} [AddCommGroup G]

theorem Chart.path (h : Chart A) : PathConnectedSpace A := by
  obtain ⟨f,hf,rfl⟩ := h
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range hf.continuous)

theorem Atlas.covers (a : Atlas X) : Node.Subdivision.Covers (setOf (@Chart X)) := by
  refine ⟨fun _ h => Chart.opened h,?_⟩
  intro x
  obtain ⟨A,hA,hx,_⟩ := a x _ isOpen_univ (Set.mem_univ _)
  exact ⟨A,hA,hx⟩

/-- On overlapping charts the local functions agree up to a locally
constant additive shift. It suffices to compare nested chart domains. -/
def Compatible (f : Set X → X → G) : Prop :=
  ∀ {A B}, Chart A → Chart B → A ⊆ B → ∃ t, ∀ x ∈ A, f A x = f B x + t

theorem Compatible.map {f : Set X → X → G} (h : Compatible f) (i : G →+ K) :
    Compatible (fun A x => i (f A x)) := by
  intro A B hA hB he
  obtain ⟨t,ht⟩ := h hA hB he
  exact ⟨i t,fun x hx => (congrArg i (ht x hx)).trans (map_add i _ _)⟩

theorem Compatible.const (a : Atlas X) {f : Set X → X → G} (h : Compatible f)
    (hA : Chart A) (hB : Chart B) {σ : (Sing X) _⦋n⦌}
    (h₁ : Inside A σ) (h₂ : Inside B σ) (s t : Domain n) :
    f A (morph σ s) - f B (morph σ s) = f A (morph σ t) - f B (morph σ t) := by
  let g (u : Domain n) := f A (morph σ u) - f B (morph σ u)
  suffices e : IsLocallyConstant g from e.apply_eq_of_preconnectedSpace s t
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro u
  obtain ⟨D,hD,hu,i⟩ := a (morph σ u) _ (hA.opened.inter hB.opened) ⟨h₁ u.down,h₂ u.down⟩
  obtain ⟨c,hc⟩ := h hD hA (i.trans Set.inter_subset_left)
  obtain ⟨d,hd⟩ := h hD hB (i.trans Set.inter_subset_right)
  have he (v : Domain n) (hv : morph σ v ∈ D) : g v = d - c := by
    have e := (hc _ hv).symm.trans (hd _ hv)
    unfold g
    exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))
  exact Filter.eventually_of_mem (((morph σ).hom.continuous).continuousAt
    (hD.opened.mem_nhds hu)) fun v hv => (he v hv).trans (he u hu).symm

def values (f : X → K) : SC X K 0 := assign (Sing X) (fun σ => f (morph σ default))

theorem at_vertex (f : X → K) (σ : (Sing X) _⦋0⦌) :
    values f (simplex (Sing X) σ) = f (morph σ default) := assign_simplex _ _ _

theorem slope (f : X → K) (σ : (Sing X) _⦋1⦌) :
    deriv (values f) (simplex (Sing X) σ) =
      f (morph σ ((SimplexCategory.toTop.map (SimplexCategory.δ 0)) (default : Domain 0))) -
      f (morph σ ((SimplexCategory.toTop.map (SimplexCategory.δ 1)) (default : Domain 0))) := by
  refine (d_simplex (Sing X) (values f) σ).trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
    ← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (at_vertex f ((Sing X).δ 0 σ)) (at_vertex f ((Sing X).δ 1 σ))

theorem Compatible.slope_eq (a : Atlas X) {f : Set X → X → K} (h : Compatible f)
    (hA : Chart A) (hB : Chart B) {σ : (Sing X) _⦋1⦌}
    (h₁ : Inside A σ) (h₂ : Inside B σ) :
    deriv (values (f A)) (simplex (Sing X) σ) =
      deriv (values (f B)) (simplex (Sing X) σ) := by
  rw [slope,slope,sub_eq_sub_iff_add_eq_add]
  symm
  rw [add_comm]
  symm
  exact sub_eq_sub_iff_add_eq_add.mp (h.const a hA hB h₁ h₂ _ _)

theorem Compatible.small (a : Atlas X) {f : Set X → X → K} (h : Compatible f) :
    ∃ x : SC X K 1, ∀ U, Chart U → cut (sub U) K 1 x =
      cut (sub U) K 1 (deriv (values (f U))) := by
  classical
  have he (σ : (Sing X) _⦋1⦌) : ∃ t, ∀ U, Chart U → Inside U σ →
      t = deriv (values (f U)) (simplex (Sing X) σ) := by
    by_cases hσ : ∃ U, Chart U ∧ Inside U σ
    · obtain ⟨U,hu,hσ⟩ := hσ
      exact ⟨_,fun V hv h' => h.slope_eq a hu hv hσ h'⟩
    exact ⟨0,fun U hu h' => False.elim (hσ ⟨U,hu,h'⟩)⟩
  choose t ht using he
  refine ⟨assign (Sing X) t,?_⟩
  intro U hu
  apply simplex_ext (P := Sing (space U))
  intro σ
  exact (cut_apply _ _ σ).trans ((assign_simplex _ t _).trans
    ((ht (image (sub U) σ) U hu (fun s => (morph σ (ULift.up s)).property)).trans
      (cut_apply _ _ σ).symm))

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
