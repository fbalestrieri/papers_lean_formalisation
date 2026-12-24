import ConjectureE.GeometricCohomology.Restriction.SliceCohomology

/-! # The exterior of a small convex set in a real three-ball -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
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

open Support
variable {P Q R : Set X}

open Metric
open scoped unitInterval

theorem good_contractible (P : Set X) [ContractibleSpace P] (K : Type) [CommRing K] :
    GoodPair P K := ⟨inferInstance,contractible_zero _ K 0⟩

theorem good_of_retraction {P : Set Y} (f : space P ⟶ space A) (g : space A ⟶ space P)
    (h : TopCat.Homotopy (𝟙 (space A)) (g ≫ f)) (hp : GoodPair P K) : GoodPair A K := by
  obtain ⟨hP,h₁⟩ := hp
  constructor
  · rw [pathConnectedSpace_iff]
    refine ⟨⟨f (Classical.arbitrary (space P))⟩,fun x y => ?_⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined (g x) (g y)
    exact ⟨((h.evalAt x).trans (p.map f.hom.continuous)).trans (h.evalAt y).symm⟩
  have he (z : Singular (space A) K 1) : z = 0 := by
    calc
      _ = restrict (𝟙 _) K 1 z := (restrict_id z).symm
      _ = 0 := by
        rw [restrict_homotopy h,restrict_comp,Subsingleton.elim (restrict f K 1 z) 0,map_zero]
  exact ⟨fun x y => (he x).trans (he y).symm⟩

abbrev Three := Sphere.E

theorem punctured_good (K : Type) [CommRing K] :
    GoodPair (Y := TopCat.of Three) Sphere.punctured K := by
  haveI := Sphere.punctured_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := Sphere.punctured_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  haveI := Sphere.axial_connected
  let q := Sphere.half_cover Sphere.axial_open 2
  exact ⟨Sphere.covered_connected Sphere.axial_open (Set.nonempty_coe_sort.mp inferInstance),
    q.square.one_zero q.comm K⟩

namespace ConvexExterior

variable {C : Set Three} {r : ℝ} {x c : Three}

def exterior (r : ℝ) (C : Set Three) := ball (0 : Three) (6*r) \ C

theorem escape (h : Convex ℝ C) (hc : c ∈ C) (hx : x ∉ C)
    {s : ℝ} (hs : 1 ≤ s) : c + s • (x-c) ∉ C := by
  intro he
  have hp := zero_lt_one.trans_le hs
  have ht := h.add_smul_sub_mem hc he
    (show s⁻¹ ∈ Set.Icc (0 : ℝ) 1 from ⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ hs⟩)
  rw [add_sub_cancel_left,inv_smul_smul₀ hp.ne',add_sub_cancel] at ht
  exact hx ht

def radius (r : ℝ) (v : Three) : ℝ := 3*r / ‖v‖

theorem radius_mul (r : ℝ) {v : Three} (hv : v ≠ 0) : radius r v * ‖v‖ = 3*r :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)

theorem distant (hr : 0 < r) (hc : ‖c‖ ≤ r) (hC : ∀ y ∈ C, ‖y‖ ≤ r)
    {v : Three} {s : ℝ} (hs : 3*r ≤ s * ‖v‖) : c + s • v ∉ C := by
  intro he
  have h := norm_sub_le (c + s • v) c
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
  linarith [hC _ he,mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg v)]

theorem outer (hr : 0 < r) (hc : ‖c‖ ≤ r) (hC : ∀ y ∈ C, ‖y‖ ≤ r)
    {v : Three} (hv : v ≠ 0) : c + radius r v • v ∈ exterior r C := by
  refine ⟨?_,distant hr hc hC (radius_mul r hv).ge⟩
  have he := norm_add_le c (radius r v • v)
  have hn : 0 ≤ radius r v := div_nonneg (by positivity) (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,radius_mul r hv] at he
  rw [mem_ball,dist_zero_right]
  linarith

theorem segment (hr : 0 < r) (hc : c ∈ C) (hC : ∀ y ∈ C, ‖y‖ ≤ r)
    (h : Convex ℝ C) (hx : x ∈ exterior r C) (t : I) :
    x + t.val • (c + radius r (x-c) • (x-c) - x) ∈ exterior r C := by
  have hn : x - c ≠ 0 := sub_ne_zero.mpr (fun e => hx.2 (e.symm ▸ hc))
  have ho := outer hr (hC _ hc) hC hn
  refine ⟨(convex_ball _ _).add_smul_sub_mem hx.1 ho.1 t.property,?_⟩
  let d := radius r (x-c)
  let s := 1 - t.val + t.val * d
  rw [show x + t.val • (c + radius r (x-c) • (x-c) - x) = c + s • (x-c) by
    unfold s d; module]
  rcases le_or_gt 1 s with he|he
  · exact escape h hc hx.2 he
  apply distant hr (hC _ hc) hC
  rw [← radius_mul r hn]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases ht : 1 ≤ d
  · exact (False.elim (by
      have := mul_nonneg t.property.1 (sub_nonneg.mpr ht)
      change 1 - t.val + t.val * d < 1 at he
      linarith))
  change d ≤ 1 - t.val + t.val * d
  linarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (le_of_not_ge ht))]

def orbit (hr : 0 < r) (hc : c ∈ C) (hC : ∀ y ∈ C, ‖y‖ ≤ r) :
    space Sphere.punctured ⟶ space (exterior r C) := by
  refine TopCat.ofHom ⟨fun v => ⟨c + radius r v.val • v.val,
    outer hr (hC _ hc) hC ((Sphere.punctured_iff _).mp v.property)⟩,?_⟩
  have he : Continuous (fun v : Sphere.punctured => radius r v.val) :=
    continuous_const.div continuous_subtype_val.norm
      (fun v => norm_ne_zero_iff.mpr ((Sphere.punctured_iff _).mp v.property))
  exact (continuous_const.add (he.smul continuous_subtype_val)).subtype_mk _

def difference (r : ℝ) (hc : c ∈ C) : space (exterior r C) ⟶ space Sphere.punctured :=
  TopCat.ofHom ⟨fun x => ⟨x.val-c,(Sphere.punctured_iff _).mpr
    (sub_ne_zero.mpr (fun e => x.property.2 (e.symm ▸ hc)))⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

def deformation (hr : 0 < r) (hc : c ∈ C) (hC : ∀ y ∈ C, ‖y‖ ≤ r) (h : Convex ℝ C) :
    TopCat.Homotopy (𝟙 (space (exterior r C))) (difference r hc ≫ orbit hr hc hC) := by
  let f := difference r hc ≫ orbit hr hc hC
  refine
    { toContinuousMap :=
        ⟨fun p => ⟨p.2.val + p.1.val • ((f p.2).val - p.2.val),
          segment hr hc hC h p.2.property p.1⟩,?_⟩
      map_zero_left := ?_
      map_one_left := ?_ }
  · have he : Continuous (fun p : I × exterior r C => (f p.2).val) :=
      continuous_subtype_val.comp (f.hom.continuous.comp continuous_snd)
    exact ((continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (he.sub (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  · intro x
    apply Subtype.ext
    change x.val + (0 : ℝ) • ((f x).val - x.val) = x.val
    rw [zero_smul,add_zero]
  · intro x
    apply Subtype.ext
    change x.val + (1 : ℝ) • ((f x).val - x.val) = (f x).val
    rw [one_smul,add_sub_cancel]

theorem good (hr : 0 < r) (hC : ∀ y ∈ C, ‖y‖ ≤ r) (h : Convex ℝ C) (K : Type) [CommRing K] :
    GoodPair (Y := TopCat.of Three) (exterior r C) K := by
  rcases C.eq_empty_or_nonempty with rfl|⟨c,hc⟩
  · rw [exterior,Set.diff_empty]
    haveI := (convex_ball (0 : Three) (6*r)).contractibleSpace ⟨_,mem_ball_self (by positivity)⟩
    exact good_contractible _ _
  exact good_of_retraction (X := TopCat.of Three) (Y := TopCat.of Three)
    (orbit hr hc hC) (difference r hc) (deformation hr hc hC h) (punctured_good K)

end ConvexExterior
end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
