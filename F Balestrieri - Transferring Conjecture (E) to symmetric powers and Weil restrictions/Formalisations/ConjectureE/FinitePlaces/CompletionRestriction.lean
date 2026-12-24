import ConjectureE.FinitePlaces.InducedPlace

/-! # Restriction of finite places and maps of completions

Restriction to the smaller number field is still nontrivial. A place
above a given one therefore makes its completion a continuous algebra
over the completion at the given place.
-/

open NumberField IsDedekindDomain
namespace ConjectureE.FinitePlaces
noncomputable section

variable (k : Type) [Field k] [NumberField k] {K : Type} [Field K] [NumberField K]
  [Algebra k K] (w : FinitePlace K)

theorem restricted_nontrivial :
    (place (algebraMap k (Completion w))).IsNontrivial := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot (𝓞 k) w.maximalIdeal.ne_bot)
  refine ⟨algebraMap (𝓞 k) k x, (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx',
    ne_of_lt ?_⟩
  change ‖algebraMap k (Completion w) (algebraMap (𝓞 k) k x)‖ < 1
  rw [IsScalarTower.algebraMap_apply k K (Completion w),
    ← IsScalarTower.algebraMap_apply (𝓞 k) k K,
    IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K]
  exact (FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal _).mpr hx

def below : FinitePlace k :=
  FinitePlace.mk (inducedPrime _ (nonarchimedean _) (restricted_nontrivial k w))

variable {k} (v : FinitePlace k)

def Over : Prop := v.val.IsEquiv (place (algebraMap k (Completion w)))

theorem below_over : Over w (below k w) :=
  (induced_equiv _ _ (restricted_nontrivial k w)).symm

theorem over_iff : Over w v ↔ below k w = v := by
  constructor
  · intro h
    exact unique_place (AbsoluteValue.IsEquiv.trans (below_over w) (AbsoluteValue.IsEquiv.symm h))
  · rintro rfl
    exact below_over w

variable {v w}

abbrev overAlgebra (h : Over w v) : Algebra (Completion v) (Completion w) :=
  (extend (algebraMap k (Completion w)) v h).toAlgebra

theorem completionScalars (h : Over w v) :
    letI := overAlgebra h
    IsScalarTower k (Completion v) (Completion w) := by
  letI := overAlgebra h
  exact IsScalarTower.of_algebraMap_eq fun x => (extend_map _ _ h x).symm

theorem overContinuous (h : Over w v) :
    letI := overAlgebra h
    ContinuousSMul (Completion v) (Completion w) := by
  letI := overAlgebra h
  have hc : Continuous (algebraMap (Completion v) (Completion w)) := continuous_extend _ _ h
  constructor
  simp only [Algebra.smul_def]
  exact (hc.comp continuous_fst).mul continuous_snd

end
end ConjectureE.FinitePlaces
