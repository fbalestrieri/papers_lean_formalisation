import ConjectureE.GeometricCohomology.Restriction.AbelianTorsors

/-! # Orientation of manifolds with vanishing first homology -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

variable [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
theorem multiplicative (a : Atlas X) [Subsingleton (integral X 1)]
    (f : Set X → X → Kˣ) (hf : ∀ {U V}, Chart U → Chart V → U ⊆ V →
      ∃ t, ∀ x ∈ U, f U x = f V x * t) :
    ∃ g : X → Kˣ, ∀ U, Chart U → ∃ t, ∀ x ∈ U, f U x = g x * t :=
  Compatible.global (G := Additive Kˣ) (f := fun U x => Additive.ofMul (f U x)) a hf

theorem point_nonzero (a : Atlas X) (K : Type) [Field K] (x : X) :
    ∃ z : Hc ({x} : Set X) K 4, z ≠ 0 := by
  obtain ⟨U,hU,hx,_⟩ := a x _ isOpen_univ (Set.mem_univ _)
  obtain ⟨e⟩ := hU.middle K
  let g := (LinearEquiv.ofBijective _ (hU.point_bijective hx K 2)).trans e
  exact ⟨g.symm 1,by simp⟩

abbrev along {x : X} (hx : x ∈ A) (z : Hc ({x} : Set X) K 4) : Hc A K 4 :=
  extend (Set.singleton_subset_iff.mpr hx) K 4 z

theorem chart_ratio (hA : Chart A) (hB : Chart B) (i : A ⊆ B)
    (e : Hc A K 4 ≃ₗ[K] K) (f : Hc B K 4 ≃ₗ[K] K) :
    ∃ t : Kˣ, ∀ z, e z = f (extend i K 4 z) * t.val := by
  let u := LinearEquiv.ofBijective _ (hA.bijective hB i K 2)
  let g := (u.trans f).symm.trans e
  refine ⟨Units.mk0 (g 1) (by simp),?_⟩
  intro z
  change e z = f (u z) * g 1
  calc
    _ = g (f (u z)) := by simp [g]
    _ = f (u z) * g 1 := by
      simpa only [smul_eq_mul,mul_one] using g.map_smul (f (u z)) 1

theorem chart_units (K : Type) [Field K] (z : ∀ x : X, Hc ({x} : Set X) K 4)
    (hz : ∀ x, z x ≠ 0) :
    ∃ f : Set X → X → Kˣ, ∀ U, Chart U →
      ∃ e : Hc U K 4 ≃ₗ[K] K, ∀ x, ∀ hx : x ∈ U, e (along hx (z x)) = (f U x).val := by
  classical
  have he (U : Set X) : ∃ f : X → Kˣ, Chart U →
      ∃ e : Hc U K 4 ≃ₗ[K] K, ∀ x, ∀ hx : x ∈ U, e (along hx (z x)) = (f x).val := by
    by_cases h : Chart U
    · obtain ⟨e⟩ := h.middle K
      have h' (x : X) (hx : x ∈ U) : e (along hx (z x)) ≠ 0 := by
        intro he
        exact hz x ((h.point_bijective hx K 2).1
          (e.injective (he.trans (by rw [map_zero,map_zero]))))
      exact ⟨fun x => if hx : x ∈ U then Units.mk0 _ (h' x hx) else 1,
        fun _ => ⟨e,fun x hx => by simp [hx]⟩⟩
    exact ⟨fun _ => 1,fun h' => False.elim (h h')⟩
  choose f hf using he
  exact ⟨f,hf⟩

/-- Orient the point groups over any field by trivializing the torsor
of generators of their one-dimensional vector spaces. -/
theorem orientation (a : Atlas X) [Subsingleton (integral X 1)] (K : Type) [Field K] :
    ∃ z : ∀ x : X, closedForms ({x} : Set X) K 4,
      ∀ U, Chart U → ∃ e : Hc U K 4 ≃ₗ[K] K,
        ∀ x, ∀ hx : x ∈ U, e (along hx (hc (z x))) = 1 := by
  choose v hv using point_nonzero a K
  obtain ⟨f,hf⟩ := chart_units K v hv
  have he {U V} (hu : Chart (X := X) U) (hv : Chart V) (i : U ⊆ V) :
      ∃ t, ∀ x ∈ U, f U x = f V x * t := by
    obtain ⟨e,he⟩ := hf U hu
    obtain ⟨e',he'⟩ := hf V hv
    obtain ⟨t,ht⟩ := chart_ratio hu hv i e e'
    refine ⟨t,fun x hx => Units.ext ?_⟩
    rw [Units.val_mul,← he x hx,← he' x (i hx),ht]
    exact congrArg (fun w => e' w * t.val) (extend_comp _ _ _)
  obtain ⟨g,hg⟩ := multiplicative a f he
  choose z hz using fun x => (exactForms ({x} : Set X) K 4).mkQ_surjective
    (((g x)⁻¹).val • v x)
  refine ⟨z,fun U hU => ?_⟩
  obtain ⟨e,he⟩ := hf U hU
  obtain ⟨t,ht⟩ := hg U hU
  refine ⟨e.trans (LinearEquiv.smulOfUnit t⁻¹),fun x hx => ?_⟩
  change (t⁻¹ : Kˣ).val * e (along hx ((exactForms _ _ _).mkQ (z x))) = 1
  unfold along at he
  rw [hz,along,map_smul,map_smul,he x hx,ht x hx,Units.val_mul,
    smul_eq_mul,← mul_assoc ((g x)⁻¹).val,Units.inv_mul,one_mul,Units.inv_mul]

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
