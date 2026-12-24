import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # The finite place induced by a non-Archimedean field embedding

A nontrivial ultrametric norm pulled back to a number field determines
a unique height-one prime of its ring of integers. Agreement on the
strict unit ball at integral arguments suffices to identify the place.
-/

open NumberField IsDedekindDomain
namespace ConjectureE.FinitePlaces
noncomputable section

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

def unitBall : ValuationSubring K :=
  ValuationSubring.ofSubring
    { carrier := {x | v x ≤ 1}
      zero_mem' := by change v 0 ≤ 1; simp
      one_mem' := by change v 1 ≤ 1; simp
      add_mem' := fun {x y} hx hy => (hv x y).trans (max_le hx hy)
      mul_mem' := by
        intro x y hx hy
        change v (x*y) ≤ 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) hx).trans hy
      neg_mem' := by intro x hx; change v (-x) ≤ 1; rwa [map_neg_eq_map] }
    (by
      intro x
      change v x ≤ 1 ∨ v x⁻¹ ≤ 1
      rw [map_inv₀]
      exact (le_total (v x) 1).imp_right inv_le_one_of_one_le₀)

include hv in
theorem integral_bound {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let V := unitBall v hv
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (hx.tower_top : IsIntegral V x)
  rw [← hy]
  exact y.property

include hv in
theorem integer_bound (x : 𝓞 K) : v (algebraMap (𝓞 K) K x) ≤ 1 :=
  integral_bound v hv x.property

variable [NumberField K]

def center : Ideal (𝓞 K) where
  carrier := {x | v (algebraMap (𝓞 K) K x) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change v (algebraMap (𝓞 K) K (x+y)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (hv _ _) (max_lt hx hy)
  smul_mem' := by
    intro r x hx
    change v (algebraMap (𝓞 K) K (r*x)) < 1
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) (integer_bound v hv r)) hx

omit [NumberField K] in
theorem center_prime : (center v hv).IsPrime := by
  constructor
  · intro h
    have H : (1 : 𝓞 K) ∈ center v hv := by rw [h]; trivial
    change v (algebraMap (𝓞 K) K 1) < 1 at H
    simp at H
  · intro x y h
    change v (algebraMap (𝓞 K) K (x*y)) < 1 at h
    rw [map_mul, map_mul] at h
    by_contra! h'
    exact (not_le_of_gt h) (one_le_mul_of_one_le_of_one_le (not_lt.mp h'.1) (not_lt.mp h'.2))

theorem center_nonzero (nt : v.IsNontrivial) : center v hv ≠ ⊥ := by
  obtain ⟨x,hx,h⟩ := nt.exists_abv_lt_one
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by intro ha; apply hx; rw [← e,ha,map_zero,zero_div]
  have hb' : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
  have H : a ∈ center v hv := by
    change v (algebraMap (𝓞 K) K a) < 1
    rw [← (eq_div_iff hb').mp e.symm, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (integer_bound v hv b)) h
  exact fun eq => ha ((Ideal.mem_bot).mp (eq ▸ H))

def inducedPrime (nt : v.IsNontrivial) : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨center v hv,center_prime v hv,center_nonzero v hv nt⟩

theorem induced_equiv (nt : v.IsNontrivial) :
    v.IsEquiv (FinitePlace.mk (inducedPrime v hv nt)).val := by
  let w := inducedPrime v hv nt
  let u := (FinitePlace.mk w).val
  have key (a : 𝓞 K) : v (algebraMap (𝓞 K) K a) < 1 ↔ u (algebraMap (𝓞 K) K a) < 1 :=
    (FinitePlace.norm_lt_one_iff_mem K w a).symm
  apply AbsoluteValue.isEquiv_iff_lt_one_iff.mpr
  intro x
  obtain ⟨a,b,h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq x
  have hb : u (algebraMap (𝓞 K) K b) = 1 :=
    (FinitePlace.norm_eq_one_iff_notMem K w b).mpr b.property
  have hb' : v (algebraMap (𝓞 K) K b) = 1 :=
    le_antisymm (integer_bound v hv _) (not_lt.mp b.property)
  change v x < 1 ↔ u x < 1
  rcases h with h | h
  · have eq := key a
    rwa [← h,map_mul,map_mul,hb,hb',mul_one,mul_one] at eq
  · have H : ∀ t : AbsoluteValue K ℝ, t (algebraMap (𝓞 K) K b) = 1 →
        t (algebraMap (𝓞 K) K a) ≤ 1 → ¬ t x < 1 := by
      intro t ht ht' hx
      rw [← h,map_mul] at ht
      exact (lt_of_le_of_lt (mul_le_of_le_one_right (t.nonneg _) ht') hx).ne ht
    exact iff_of_false (H v hb' (integer_bound v hv a)) (H u hb (FinitePlace.norm_le_one K w a))

theorem unique_place {u w : FinitePlace K} (h : u.val.IsEquiv w.val) : u = w := by
  apply FinitePlace.maximalIdeal_injective
  apply HeightOneSpectrum.ext
  ext x
  rw [← FinitePlace.norm_lt_one_iff_mem K, ← FinitePlace.norm_lt_one_iff_mem K,
    FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_eq]
  exact AbsoluteValue.isEquiv_iff_lt_one_iff.mp h _

theorem finite_nontrivial (w : FinitePlace K) : w.val.IsNontrivial := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  refine ⟨algebraMap (𝓞 K) K x,
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx', ne_of_lt ?_⟩
  rw [← FinitePlace.coe_apply, ← FinitePlace.norm_embedding_eq]
  exact (FinitePlace.norm_lt_one_iff_mem K _ _).mpr hx

abbrev Completion (w : FinitePlace K) := w.maximalIdeal.adicCompletion K

theorem norm_map (w : FinitePlace K) (x : K) :
    ‖algebraMap K (Completion w) x‖ = w.val x := FinitePlace.norm_embedding_eq w x

abbrev nontriviallyNormed (w : FinitePlace K) : NontriviallyNormedField (Completion w) := by
  refine NontriviallyNormedField.mk ?_
  obtain ⟨x,hx,h⟩ := (finite_nontrivial w).exists_abv_lt_one
  refine ⟨(algebraMap K (Completion w) x)⁻¹, ?_⟩
  rw [norm_inv, norm_map]
  exact one_lt_inv₀ (w.val.pos_iff.mpr hx) |>.mpr h

variable {E : Type} [NormedField E] (φ : K →+* E)

omit [NumberField K] in
theorem nonarchimedean [IsUltrametricDist E] : IsNonarchimedean (place φ) := by
  intro x y
  change ‖φ (x + y)‖ ≤ max ‖φ x‖ ‖φ y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..

variable (w : FinitePlace K) (h : w.val.IsEquiv (place φ))

open Topology Filter UniformSpace

include h in
theorem continuous_withVal :
    Continuous (φ.comp (WithVal.equiv (w.maximalIdeal.valuation K)).toRingHom) := by
  obtain ⟨c,hc,he⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  let V := WithVal (w.maximalIdeal.valuation K)
  let i : V →+* Completion w := UniformSpace.Completion.coeRingHom
  have H : Tendsto (fun x : V => ‖i x‖) (𝓝 0) (𝓝 0) := by
    have H : Continuous i := UniformSpace.Completion.continuous_coe _
    simpa using H.norm.tendsto 0
  have Hr := H.rpow_const (p := c) (Or.inr hc.le)
  rw [Real.zero_rpow hc.ne'] at Hr
  refine Hr.congr' (Eventually.of_forall fun x => ?_)
  let y := WithVal.equiv (w.maximalIdeal.valuation K) x
  change ‖algebraMap K (Completion w) y‖ ^ c = place φ y
  rw [norm_map]
  exact congrFun he y

variable [CompleteSpace E]

def extend (h : w.val.IsEquiv (place φ)) : Completion w →+* E :=
  UniformSpace.Completion.extensionHom _ (continuous_withVal φ w h)

theorem extend_map (x : K) : extend φ w h (algebraMap K (Completion w) x) = φ x :=
  UniformSpace.Completion.extensionHom_coe _ (continuous_withVal φ w h)
    ((WithVal.equiv _).symm x)

theorem continuous_extend : Continuous (extend φ w h) :=
  UniformSpace.Completion.continuous_extension

end
end ConjectureE.FinitePlaces
