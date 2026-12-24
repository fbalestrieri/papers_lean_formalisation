import ConjectureE.ComparisonTheory.GodementCochains
import Mathlib.Topology.Compactness.Paracompact

/-! # Locally finite selectors and fine singular cochains -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory TopologicalSpace Lefschetz.Support
open Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial

namespace Co

variable {X Y Z : TopCat.{0}} {x y : X} {K L : Type} [CommRing K] [CommRing L]
    {n m : ℕ}

/-- A selector for an open cover with locally finite range whose fibres have
closures contained in the prescribed cover. -/
theorem selector [T2Space X] [ParacompactSpace X] (U : X → Set X)
    (hu : ∀ x, U x ∈ 𝓝 x) :
    ∃ k : X → X, (∀ i x, x ∉ U i → ∀ᶠ y in 𝓝 x, k y ≠ i) ∧
      ∀ x, ∃ I : Finset X, ∀ᶠ y in 𝓝 x, k y ∈ I := by
  classical
  choose V hv hc hs using fun x => exists_mem_nhds_isClosed_subset (hu x)
  obtain ⟨W,-,hw,hf,hi⟩ := precise_refinement (fun x => interior (V x))
    (fun _ => isOpen_interior) (Set.iUnion_eq_univ_iff.mpr fun x =>
      ⟨x,mem_interior_iff_mem_nhds.mpr (hv x)⟩)
  choose k hk using Set.iUnion_eq_univ_iff.mp hw
  refine ⟨k,?_,?_⟩
  · intro i x hx
    have h : x ∉ V i := fun e => hx (hs i e)
    filter_upwards [(hc i).isOpen_compl.eventually_mem h] with y hy
    exact fun e => hy (e ▸ interior_subset (hi _ (hk y)))
  · intro x
    obtain ⟨T,ht,hT⟩ := hf x
    refine ⟨hT.toFinset,?_⟩
    filter_upwards [ht] with y hy using hT.mem_toFinset.mpr ⟨y,hk y,hy⟩

abbrev start (σ : (Sing X) _⦋n⦌) : X := morph σ (ULift.up (vertices n 0))

def weight (g : X → K) (n : ℕ) : SC X K n →+ SC X K n where
  toFun := fun u => assign (Sing X) (fun σ => g (start σ) * u (simplex (Sing X) σ))
  map_zero' := by
    apply simplex_ext (P := Sing X)
    intro σ
    rw [assign_simplex,LinearMap.zero_apply,mul_zero]
    rfl
  map_add' u v := by
    apply simplex_ext (P := Sing X)
    intro σ
    rw [LinearMap.add_apply,assign_simplex,assign_simplex,assign_simplex,← mul_add]
    rfl

theorem weight_eval (g : X → K) (u : SC X K n) (σ : (Sing X) _⦋n⦌) :
    weight g n u (simplex (Sing X) σ) = g (start σ) * u (simplex (Sing X) σ) :=
  assign_simplex _ _ _

def mult (g : X → K) (n : ℕ) : System.Hom (co X K n) (co X K n) id :=
  System.germMap _ _ continuous_id (weight g n) (by
    intro x u hu
    obtain ⟨U,hU,hy,h⟩ := outside.mp hu
    refine outside.mpr ⟨U,hU,hy,(vanishes_iff _ _).mpr ?_⟩
    intro σ hσ
    rw [weight_eval,(vanishes_iff _ _).mp h σ hσ,mul_zero])

theorem mult_off (g : X → K) (n : ℕ) (hg : ∀ᶠ y in 𝓝 x, g y = 0)
    (v : (co X K n).G x) : (mult g n).app x v = 0 := by
  obtain ⟨u,rfl⟩ := germ_surj x K n v
  obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hg
  refine (germ_zero x (weight g n u)).mpr ⟨U,ho,hx,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  rw [weight_eval,hU _ (hσ (vertices n 0)),zero_mul]

theorem mult_total (g : X → X → K) (n : ℕ) (I : Finset X)
    (hg : ∀ᶠ y in 𝓝 x, ∑ i ∈ I, g i y = 1) (v : (co X K n).G x) :
    ∑ i ∈ I, (mult (g i) n).app x v = v := by
  obtain ⟨u,rfl⟩ := germ_surj x K n v
  change ∑ i ∈ I, germ x K n (weight (g i) n u) = germ x K n u
  rw [← map_sum,← sub_eq_zero,← map_sub,germ_zero]
  obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hg
  refine ⟨U,ho,hx,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  rw [LinearMap.sub_apply,LinearMap.sum_apply]
  simp only [weight_eval,← Finset.sum_mul,hU _ (hσ (vertices n 0)),one_mul,sub_self]

theorem fine (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] (K : Type) [CommRing K] (n : ℕ) :
    (co X K n).Fine := by
  classical
  intro U hu
  obtain ⟨k,hk,hf⟩ := selector U hu
  let g := fun i y => if k y = i then (1:K) else 0
  refine ⟨⟨fun i => mult (g i) n,?_,?_⟩⟩
  · intro i x hx
    filter_upwards [eventually_eventually_nhds.mpr (hk i x hx)] with y hy
    exact mult_off (g i) n (hy.mono fun _ h => if_neg h)
  · intro x
    obtain ⟨I,hI⟩ := hf x
    refine ⟨I,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hI] with y hy
    refine ⟨fun i hi => mult_off (g i) n (hy.mono fun z hz => if_neg
      (fun he : k z = i => hi (he ▸ hz))),mult_total g n I ?_⟩
    filter_upwards [hy] with z hz
    simp [g,hz]

end Co

end Godement

end
end ConjectureE.GeometricCohomology
